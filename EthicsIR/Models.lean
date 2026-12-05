import EthicsIR.Consequences

namespace EthicsIR

variable {A C M F : Type}

/-- An executable two-level model. -/
def binary [DecidableEq A] (p : Case A C M F) : Nat := if p.outsider then 1 else 0

theorem binary_law [DecidableEq A] : Law (· < ·) (binary (A := A) (C := C) (M := M) (F := F)) := by
  intro p q e
  simp [binary, e.sides.1, e.sides.2]

/-- Every prescribed assignment on basic acts extends to a model. -/
theorem basic_scores_free [DecidableEq A] (g : C → A → List A → F → Nat) :
    ∃ L : Case A C M F → Nat, Law (· < ·) L ∧
      ∀ c a bs f, L ⟨.basic c a bs, f⟩ = g c a bs f := by
  let L := fun p : Case A C M F =>
    match p.act with
    | .basic c a bs => g c a bs p.facts
    | .intervene .. => binary p
  refine ⟨L, ?_, fun _ _ _ _ => rfl⟩
  intro p q e
  cases e with
  | intro k m f h hi ho => exact binary_law (.intro k m f h hi ho)

/-- Add a baseline that agrees on a matched pair. Only used to construct models. -/
def weighted [DecidableEq A] (base : Case A C M F → Nat) (p : Case A C M F) : Nat :=
  2 * base p + binary p

theorem weighted_lt [DecidableEq A] (base : Case A C M F → Nat) {p q}
    (e : Edge p q) (h : base p = base q) : weighted base p < weighted base q := by
  simp [weighted, binary, e.sides.1, e.sides.2, h]

def depthRank [DecidableEq A] (p : Case A C M F) := weighted (fun q => q.act.depth) p

theorem depthRank_law [DecidableEq A] :
    Law (· < ·) (depthRank (A := A) (C := C) (M := M) (F := F)) := by
  intro p q e
  apply weighted_lt _ e
  cases e with
  | intro _ _ _ matchTU _ _ => simp [Action.depth, matchTU.sameDepth]

theorem depthRank_increases [DecidableEq A] (k : Kind) (m : M) (a : A)
    (t : Action A C M) (f : F) :
    depthRank ⟨t, f⟩ < depthRank ⟨.intervene k m a t, f⟩ := by
  simp only [depthRank, weighted, Action.depth, binary]
  split <;> split <;> omega

section Separation

variable (R : Case A C M F → Case A C M F → Prop)

/-- A three-level assignment tailored to the chosen matching rule and left endpoint. -/
noncomputable def separatingRank (p x : Case A C M F) : Nat := by
  classical
  exact if x = p then 1 else if R p x then 2 else if x.outsider then 1 else 0

variable (sub : ∀ {x y}, R x y → Edge x y)
include sub

theorem separatingRank_valid (p : Case A C M F) {x y} (r : R x y) :
    separatingRank R p x < separatingRank R p y := by
  classical
  have e := sub r
  have hpx : ¬ R p x := fun h => no_successive_edges (sub h) e
  have hxy : x ≠ y := fun h => e.sides.1 (h ▸ e.sides.2)
  by_cases hx : x = p
  · subst x
    simp [separatingRank, hxy.symm, r]
  · simp only [separatingRank, if_neg hx, if_neg hpx, if_neg e.sides.1]
    split <;> simp [e.sides.2] <;> split <;> decide

/-- The exact consequence theorem also holds when matching is restricted. -/
theorem forced_iff_direct (p q : Case A C M F) :
    (∀ L : Case A C M F → Nat, (∀ {x y}, R x y → L x < L y) → L p < L q) ↔ R p q := by
  classical
  refine ⟨?_, fun e L law => law e⟩
  intro all
  apply Classical.byContradiction
  intro h
  have hh := all (separatingRank R p) (fun r => separatingRank_valid R sub p r)
  by_cases heq : q = p <;> by_cases ho : q.outsider <;>
    simp [separatingRank, heq, h, ho] at hh

end Separation

theorem forced_iff_edge (p q : Case A C M F) :
    (∀ L : Case A C M F → Nat, Law (· < ·) L → L p < L q) ↔ Edge p q :=
  forced_iff_direct Edge (fun h => h) p q

/-- Quantifying over arbitrary strict partial orders gives the same answer. -/
theorem forced_on_strict_scales_iff (R : Case A C M F → Case A C M F → Prop)
    (sub : ∀ {x y}, R x y → Edge x y) (p q : Case A C M F) :
    (∀ (V : Type) (s : StrictScale V) (L : Case A C M F → V),
      (∀ {x y}, R x y → s.lt (L x) (L y)) → s.lt (L p) (L q)) ↔ R p q := by
  refine ⟨?_, fun e _ _ _ law => law e⟩
  intro all
  apply (forced_iff_direct R sub p q).mp
  exact fun L law => all Nat ⟨(· < ·), Nat.lt_irrefl, Nat.lt_trans⟩ L law

theorem feasible_forced_iff_edge (ok : Case A C M F → Prop) {p q : Case A C M F}
    (hp : ok p) (hq : ok q) :
    (∀ L : Case A C M F → Nat, LawOn ok (· < ·) L → L p < L q) ↔ Edge p q := by
  refine ⟨fun all => (forced_iff_edge p q).mp (fun L law => all L (law.on ok)), ?_⟩
  exact fun e _ law => law hp hq e

end EthicsIR
