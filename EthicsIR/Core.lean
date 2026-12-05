import EthicsIR.Action

namespace EthicsIR

variable {A C M F V : Type}

/-- The ordinary strict partial order interpretation of "less". These are
    properties of the scale, independent of all ethical comparisons. -/
structure StrictScale (V : Type) where
  lt : V → V → Prop
  irrefl : ∀ v, ¬ lt v v
  trans : ∀ {u v w}, lt u v → lt v w → lt u w

/-- The whole case carries its other relevant, realized facts, including actor-specific facts. -/
structure Case (A C M F : Type) where
  act : Action A C M
  facts : F
  deriving DecidableEq, Repr

/-- A bijection changes names throughout the target, preserving repeated roles,
    every method and content label, the direction of each slot, and the full tree. -/
def MatchedTarget (t u : Action A C M) : Prop :=
  ∃ r s : A → A, (∀ x, s (r x) = x) ∧ (∀ x, r (s x) = x) ∧ t.rename r = u

theorem MatchedTarget.refl (t : Action A C M) : MatchedTarget t t :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, t.rename_id⟩

theorem MatchedTarget.sameDepth {t u : Action A C M} (h : MatchedTarget t u) :
    t.depth = u.depth := by
  obtain ⟨r, _, _, _, rfl⟩ := h
  exact (t.depth_rename r).symm

theorem MatchedTarget.selfActs (c : C) (a b : A) :
    MatchedTarget (Action.selfAct (M := M) c a) (.selfAct c b) := by
  classical
  let swap := fun x => if x = a then b else if x = b then a else x
  have inv : ∀ x, swap (swap x) = x := by
    intro x
    by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [swap]
  exact ⟨swap, swap, inv, inv, by simp [Action.selfAct, Action.rename, swap]⟩

/-- A direct comparison. All matched data are shared parameters. The outer
    actor may be held fixed or changed. Its membership is tested BEFORE adding it. -/
inductive Edge : Case A C M F → Case A C M F → Prop where
  | intro (k : Kind) (m : M) (facts : F) {t u : Action A C M} {a b : A}
      (matched : MatchedTarget t u) (inside : t.involves a) (outside : ¬ u.involves b) :
      Edge ⟨.intervene k m a t, facts⟩ ⟨.intervene k m b u, facts⟩

/-- Minimal union of the two readings illustrated in the source: keep either
    the outer person or the literal target fixed. -/
def OneFixed (p q : Case A C M F) : Prop :=
  Edge p q ∧ (p.act.actor = q.act.actor ∨ p.act.inner? = q.act.inner?)

/-- The sole ethical requirement, parameterized by the scale's comparison.
    Many deductions use no order laws at all. -/
def Law (lt : V → V → Prop) (L : Case A C M F → V) : Prop :=
  ∀ ⦃p q⦄, Edge p q → lt (L p) (L q)

def OneFixedLaw (lt : V → V → Prop) (L : Case A C M F → V) : Prop :=
  ∀ ⦃p q⦄, OneFixed p q → lt (L p) (L q)

theorem Law.oneFixed {lt : V → V → Prop} {L : Case A C M F → V} (law : Law lt L) :
    OneFixedLaw lt L := fun _ _ h => law h.1

/-- Restrict the same axiom to realizable cases, e.g. when facts constrain roles. -/
def LawOn (feasible : Case A C M F → Prop) (lt : V → V → Prop) (L : Case A C M F → V) : Prop :=
  ∀ ⦃p q⦄, feasible p → feasible q → Edge p q → lt (L p) (L q)

theorem Law.on {lt : V → V → Prop} {L : Case A C M F → V} (law : Law lt L)
    (feasible : Case A C M F → Prop) : LawOn feasible lt L :=
  fun _ _ _ _ e => law e

/-- A basic act has no outer intervention. -/
def Case.outsider (p : Case A C M F) : Prop :=
  match p.act with
  | .basic .. => False
  | .intervene _ _ a t => ¬ t.involves a

instance [DecidableEq A] (p : Case A C M F) : Decidable p.outsider := by
  unfold Case.outsider
  split <;> infer_instance

theorem Edge.sides {p q : Case A C M F} (e : Edge p q) : ¬ p.outsider ∧ q.outsider := by
  cases e with
  | intro _ _ _ _ hi ho => exact ⟨fun h => h hi, ho⟩

theorem no_successive_edges {p q r : Case A C M F} (e : Edge p q) : ¬ Edge q r :=
  fun e' => e'.sides.1 e.sides.2

end EthicsIR
