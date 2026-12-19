import Std

/- The originator supplied the first-person account. AI wrote this relational
   specification. No data fitting, neural substrate or default retrieval law.
   One Step is an observable distinction in a history, not a clock tick.
   A single evolving line is shared across ordinary and incidental attempts. -/
namespace Cognition

-- Opaque identifiers. Their order and arithmetic have no psychological meaning.
structure Memory where
  id : Nat
  deriving DecidableEq, Repr

structure Idea where
  id : Nat
  deriving DecidableEq, Repr

inductive Form where
  | detail | existingSummary | newSummary
  deriving DecidableEq, Repr

structure Piece where
  source : Memory
  content : Idea
  form : Form
  deriving DecidableEq, Repr

inductive Need where
  | undecided | pass | pursue
  deriving DecidableEq, Repr

-- A gap is part of EVERY connection. Visibility and disposition are distinct.
structure Gap where
  need : Need := .undecided
  noticed : Bool := false
  deriving DecidableEq, Repr

structure Link where
  gap : Gap
  next : Piece
  deriving DecidableEq, Repr

-- The problem is the anchor. Each additional item carries its incoming gap.
abbrev Line := List Link

def passable (h : Line) : Prop := ∀ x ∈ h, x.gap.need = .pass

-- An insert keeps the old tail, including a gap towards its next item.
def insertAtSite (left : Line) (x : Piece) (right : Line) : Line :=
  left ++ (⟨{}, x⟩ :: right)

inductive Check where
  | keep | correct (replacement : Piece) | drop
  deriving Repr

def applyCheck (left : Line) (x : Piece) (right : Line) : Check → Line
  | .keep => insertAtSite left x right
  | .correct y => insertAtSite left y right
  | .drop => left ++ right

inductive Signal where
  | body | surroundings | drift
  deriving Repr

inductive Route where
  | within (episode : Memory)
  | across (episode other : Memory)
  deriving Repr

-- A match is anchored to the reasoning against which it was tried.
structure Bid where
  left : Line
  piece : Piece
  right : Line
  route : Route
  deriving Repr

structure State where
  problem : Idea
  active : List Memory := []
  peripheral : List Memory := []
  pool : List Piece := []
  working : List Piece := []
  line : Line := []
  stuck : Bool := false
  pending : List Bid := []
  lastInsight : Option Piece := none
  answered : Bool := false
  deriving Repr

def beginWith (p : Idea) : State := { problem := p }

-- Parameters stand for relations left unspecified by the observation.
-- No axiom makes a judgment accurate. No distribution on the choices is assumed.
structure Rules where
  first : Idea → Memory → Prop
  spreads : Memory → Memory → Prop
  needsSummary : Memory → Prop
  hasSummary : Memory → Prop
  offers : Memory → Piece → Prop
  incidental : Signal → Memory → Prop
  reveals : Memory → Idea → Prop
  related : Memory → Memory → Prop
  width : Nat
  check : State → Line → Piece → Line → Check → Prop
  judge : State → Line → Link → Line → Need → Prop
  canReport : State → Prop
  blocked : State → Prop
  noLocalDiagnosis : State → Prop
  trial : State → Bid → Bool → Prop
  callsAttention : State → Bid → Prop
  exposes : State → Piece → Line → Link → Line → Prop

-- Selection of an abbreviation is conditional on relevance to this problem.
def suitableForm (r : Rules) (x : Piece) : Prop :=
  match x.form with
  | .detail => ¬ r.needsSummary x.source
  | .existingSummary => r.needsSummary x.source ∧ r.hasSummary x.source
  | .newSummary => r.needsSummary x.source ∧ ¬ r.hasSummary x.source

def sourced (r : Rules) (s : State) (b : Bid) : Prop :=
  match b.route with
  | .within m => m ∈ s.peripheral ∧ b.piece.source = m ∧ r.reveals m b.piece.content
  | .across m n => m ∈ s.peripheral ∧ m ≠ n ∧ b.piece.source = n ∧
      ¬ r.reveals m b.piece.content ∧ r.related m n ∧ r.reveals n b.piece.content

def anchored (s : State) (b : Bid) : Prop := s.line = b.left ++ b.right

def bringIn (s : State) (b : Bid) (rest : List Bid) : State :=
  { s with line := insertAtSite b.left b.piece b.right, pending := rest,
           lastInsight := some b.piece, stuck := false, answered := false }

def reopen (l : Line) (e : Link) (t : Line) : Line :=
  l ++ ({ e with gap := ⟨.pursue, true⟩ } :: t)

-- Concurrent checks need not be subjectively costly. No zero-cost axiom.
structure Effort where
  ordinary : Nat → Prop
  dense : Nat → Prop
  drawsFocalEffort : Nat → Prop
  interferes : Nat → Prop
  ordinaryPossible : ∃ n, 0 < n ∧ ordinary n ∧ ¬ drawsFocalEffort n
  crowdingPossible : ∃ n, 1 < n ∧ dense n ∧ interferes n

-- The relation permits interleaving. It does not impose a serial stage model.
inductive Step (r : Rules) : State → State → Prop where
  | seed (s : State) (m : Memory) (ok : r.first s.problem m) :
      Step r s { s with active := m :: s.active }
  | spread (s : State) (m n : Memory) (seen : m ∈ s.active) (ok : r.spreads m n) :
      Step r s { s with active := n :: s.active }
  | prepare (s : State) (x : Piece) (seen : x.source ∈ s.active)
      (form : suitableForm r x) (ok : r.offers x.source x) :
      Step r s { s with pool := x :: s.pool }
  | select (s : State) (batch rest : List Piece)
      (chosen : s.pool.Perm (batch ++ rest)) (someChosen : batch ≠ [])
      (bounded : (batch ++ s.working).length ≤ r.width) :
      Step r s { s with pool := rest, working := batch ++ s.working }
  | work (s : State) (left right : Line) (x : Piece) (rest : List Piece)
      (out : Check) (whereAt : s.line = left ++ right)
      (chosen : s.working.Perm (x :: rest))
      (ok : r.check s left x right out) :
      Step r s { s with working := rest, line := applyCheck left x right out, answered := false, stuck := false, lastInsight := none }
  | assess (s : State) (left right : Line) (e : Link) (d : Need)
      (whereAt : s.line = left ++ e :: right) (ok : r.judge s left e right d) :
      Step r s { s with line := left ++ ({ e with gap := { e.gap with need := d } } :: right), answered := false }
  | answer (s : State) (present : s.line ≠ []) (enough : passable s.line) (ok : r.canReport s) :
      Step r s { s with answered := true, stuck := false }
  | impasse (s : State) (fails : r.blocked s) (unknown : r.noLocalDiagnosis s) :
      Step r s { s with stuck := true, answered := false }
  | incidental (s : State) (a : Signal) (m : Memory) (ok : r.incidental a m) :
      Step r s { s with active := m :: s.active, peripheral := m :: s.peripheral }
  | miss (s : State) (b : Bid) (src : sourced r s b) (site : anchored s b)
      (no : r.trial s b false) : Step r s s
  | fit (s : State) (b : Bid) (src : sourced r s b) (site : anchored s b)
      (yes : r.trial s b true) :
      Step r s { s with pending := b :: s.pending }
  | notice (s : State) (b : Bid) (rest : List Bid) (queued : s.pending.Perm (b :: rest))
      (site : anchored s b) (called : r.callsAttention s b) :
      Step r s (bringIn s b rest)
  | discover (s : State) (x : Piece) (l t : Line) (e : Link)
      (present : s.lastInsight = some x) (site : s.line = l ++ e :: t)
      (unseen : e.gap.noticed = false) (ok : r.exposes s x l e t) :
      Step r s { s with line := reopen l e t, answered := false }

inductive Run (r : Rules) : State → State → Prop where
  | same (s : State) : Run r s s
  | more {a b c : State} : Run r a b → Step r b c → Run r a c

end Cognition
