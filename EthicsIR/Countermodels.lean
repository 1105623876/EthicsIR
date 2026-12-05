import EthicsIR.Models

namespace EthicsIR.Countermodels
open Action

abbrev Act := Action Nat Nat Nat
abbrev Trial := Case Nat Nat Nat Nat

private abbrev x (a : Nat) : Act := selfAct 0 a
private abbrev stop (a : Nat) (t : Act) := intervene .prevent 0 a t
private abbrev help (a : Nat) (t : Act) := intervene .support 0 a t
private abbrev trial (t : Act) (facts : Nat := 0) : Trial := ⟨t, facts⟩

/-- Both models satisfy Law. They agree about B versus C at the second step,
    and disagree about B's second step versus the initial intervention. -/
theorem subsequent_support_scores :
    let t := stop 1 (x 0)
    let scores := fun (L : Trial → Nat) => (L (trial t), L (trial (help 1 t)), L (trial (help 2 t)))
    scores binary = (1, 0, 1) ∧ scores depthRank = (3, 4, 5) := by decide

/-- One lawful model exhibits both signs of a one-layer change: 0 → 1 → 0. -/
theorem depth_oscillation :
    binary (trial (x 0)) < binary (trial (stop 1 (x 0))) ∧
    binary (trial (stop 1 (stop 1 (x 0)))) < binary (trial (stop 1 (x 0))) := by decide

theorem double_prevent_scores :
    binary (trial (stop 1 (stop 1 (x 0)))) = binary (trial (x 0)) ∧
    depthRank (trial (x 0)) < depthRank (trial (stop 1 (stop 1 (x 0)))) ∧
    depthRank (trial (help 1 (x 0))) < depthRank (trial (stop 1 (stop 1 (x 0)))) := by decide

/-- The very same wrapper can reverse an actual strict burden inequality. -/
theorem order_reversal :
    let p := stop 0 (x 0)
    let q := stop 1 (x 0)
    binary (trial p) < binary (trial q) ∧
      binary (trial (stop 1 q)) < binary (trial (stop 1 p)) := by decide

/-- Reordering the same two steps changes the score, even with the same subjects. -/
theorem order_of_layers_matters :
    let p := stop 0 (stop 1 (x 0))
    let q := stop 1 (stop 0 (x 0))
    (∀ a, p.involves a ↔ q.involves a) ∧ binary (trial p) < binary (trial q) := by
  constructor
  · intro a
    simp [involves, or_left_comm, or_comm]
  · decide

/-- The input to the outer intervention has the same score and membership bit;
    a full-history model may still give two different outputs. -/
private def historyBase (p : Trial) : Nat :=
  match p.act with
  | .intervene _ _ _ (.intervene .support ..) => 1
  | _ => 0

private theorem historyBase_rename (r : Nat → Nat) (k : Kind) (m a b : Nat) (t : Act) (f : Nat) :
    historyBase (trial (.intervene k m a t) f) =
      historyBase (trial (.intervene k m b (t.rename r)) f) := by
  cases t with
  | basic => rfl
  | intervene inner _ _ _ => cases inner <;> rfl

theorem history_law : Law (· < ·) (weighted historyBase) := by
  intro p q e
  apply weighted_lt _ e
  cases e with
  | intro _ _ _ h _ _ =>
    obtain ⟨r, _, _, _, rfl⟩ := h
    apply historyBase_rename

theorem inner_score_and_membership_insufficient :
    let p := stop 0 (x 0)
    let q := help 0 (x 0)
    weighted historyBase (trial p) = weighted historyBase (trial q) ∧
    p.involves 0 ∧ q.involves 0 ∧
    weighted historyBase (trial (stop 0 p)) < weighted historyBase (trial (stop 0 q)) := by decide

private def actorBase (p : Trial) : Nat := if actor p.act = 0 then 1 else 0

/-- The row-dependent offset passes within-row tests but violates Law in column A. -/
theorem actor_offset_matrix :
    let L := weighted actorBase
    ((L (trial (stop 0 (x 0))), L (trial (stop 0 (x 1)))),
     (L (trial (stop 1 (x 0))), L (trial (stop 1 (x 1))))) = ((2, 3), (1, 0)) ∧
    ¬ Law (· < ·) L := by
  constructor
  · decide
  · intro law
    have col := sameTarget_lt law.oneFixed .prevent 0 0 (x 0) (a := 0) (b := 1)
      (by decide) (by decide)
    exact (by decide : ¬ weighted actorBase (trial (stop 0 (x 0))) <
      weighted actorBase (trial (stop 1 (x 0)))) col

/-- A fixed-actor-only reading is consistent with the reverse of the self-defense example. -/
theorem fixed_actor_only :
    (∀ p q : Trial, Edge p q → actor p.act = actor q.act →
      weighted actorBase p < weighted actorBase q) ∧
    weighted actorBase (trial (stop 2 (stop 1 (x 0)))) <
      weighted actorBase (trial (stop 0 (stop 1 (x 0)))) := by
  constructor
  · intro p q e h
    exact weighted_lt _ e (by simp [actorBase, h])
  · decide

private def targetBase (p : Trial) : Nat :=
  match p.act with
  | .intervene _ _ _ t => if actor t = 0 then 1 else 0
  | .basic .. => 0

/-- A fixed-target-only reading can reverse the original fixed-actor comparison. -/
theorem fixed_target_only :
    (∀ (t : Act) (a b : Nat) (k : Kind) (m f : Nat), t.involves a → ¬ t.involves b →
      weighted targetBase (trial (.intervene k m a t) f) <
        weighted targetBase (trial (.intervene k m b t) f)) ∧
    weighted targetBase (trial (stop 0 (x 1))) < weighted targetBase (trial (stop 0 (x 0))) := by
  constructor
  · intro t a b k m f ha hb
    exact weighted_lt _ (.intro k m f (.refl t) ha hb) rfl
  · decide

/-- Allowing both names to change is strictly stronger than accepting both
    fixed-variable readings separately. -/
theorem simultaneous_change :
    let p := trial (stop 0 (x 0))
    let q := trial (stop 2 (x 1))
    Edge p q ∧ ¬ (∀ L : Trial → Nat,
      (∀ {x y}, OneFixed x y → L x < L y) → L p < L q) := by
  constructor
  · exact .intro _ _ _ (.selfActs 0 0 1) (by decide) (by decide)
  · rw [forced_iff_direct OneFixed (fun h => h.1)]
    intro h
    rcases h.2 with h | h <;> contradiction

/-- Even on the same target, changing a realized fact can reverse the comparison. -/
theorem changed_facts :
    Law (· < ·) (weighted (fun p : Trial => p.facts)) ∧
    weighted (fun p => p.facts) (trial (stop 1 (x 0)) 0) <
      weighted (fun p => p.facts) (trial (stop 0 (x 0)) 1) := by
  constructor
  · intro p q e
    exact weighted_lt _ e (by cases e; rfl)
  · decide

/-- Any two-level scale orders these mismatched cases. Three levels suffice
    to invalidate the alleged consequence, as in the general separation theorem. -/
theorem two_levels_conflate_facts :
    let p := trial (stop 0 (x 0)) 1
    let q := trial (stop 1 (x 0)) 0
    (∀ L : Trial → Nat, Law (· < ·) L → (∀ z, L z ≤ 1) → L p < L q) ∧
      ¬ (∀ L : Trial → Nat, Law (· < ·) L → L p < L q) := by
  constructor
  · intro L law bound
    have pair (f : Nat) : L (trial (stop 0 (x 0)) f) < L (trial (stop 1 (x 0)) f) :=
      sameTarget_lt law.oneFixed .prevent 0 f _ (by decide) (by decide)
    have h₁ := pair 1
    have h₀ := pair 0
    have h := bound (trial (stop 1 (x 0)) 1)
    omega
  · intro all
    exact Nat.lt_asymm (all _ changed_facts.1) changed_facts.2

private def kindBase (favored : Kind) (p : Trial) : Nat :=
  match p.act with
  | .intervene k _ _ _ => if k = favored then 0 else 1
  | .basic .. => 0

theorem kind_law (favored : Kind) : Law (· < ·) (weighted (kindBase favored)) := by
  intro p q e
  exact weighted_lt _ e (by cases e; rfl)

theorem prevent_support_all_orders :
    let p := trial (stop 1 (x 0))
    let q := trial (help 1 (x 0))
    weighted (kindBase .prevent) p < weighted (kindBase .prevent) q ∧
    binary p = binary q ∧ weighted (kindBase .support) q < weighted (kindBase .support) p := by
  decide

end EthicsIR.Countermodels
