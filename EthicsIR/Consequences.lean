import EthicsIR.Core

namespace EthicsIR
open Action

variable {A C M F V : Type} {lt : V → V → Prop} {L : Case A C M F → V}

theorem sameTarget_lt (law : OneFixedLaw lt L) (k : Kind) (m : M) (f : F)
    (t : Action A C M) {a b : A} (ha : t.involves a) (hb : ¬ t.involves b) :
    lt (L ⟨.intervene k m a t, f⟩) (L ⟨.intervene k m b t, f⟩) :=
  law ⟨.intro k m f (.refl t) ha hb, .inr rfl⟩

theorem selfDefense (law : OneFixedLaw lt L) (inner outer : M) (c : C) (f : F)
    (a b z : A) (hza : z ≠ a) (hzb : z ≠ b) :
    let t := intervene .prevent inner b (selfAct c a)
    lt (L ⟨.intervene .prevent outer a t, f⟩) (L ⟨.intervene .prevent outer z t, f⟩) := by
  apply sameTarget_lt law
  · simp [involves]
  · simp [involves, hza, hzb]

theorem proxy_subjects (m n : M) (c : C) (a b z x : A) :
    (intervene .support m b (intervene .prevent n z (selfAct c a))).involves x ↔
      x = b ∨ x = z ∨ x = a := by simp [involves]

/-- Even a first, unsolicited intervention places its author on the inside of
    all later responses to that history, while the comparator stays outside. -/
theorem priorIntervener_lt (law : OneFixedLaw lt L) (first next : Kind) (m n : M) (f : F)
    (t : Action A C M) (a z : A) (layers : List (Layer A M))
    (hz : ¬ t.involves z) (hne : z ≠ a) (hrest : z ∉ layers.map Layer.actor) :
    let u := wrap layers (intervene first m a t)
    lt (L ⟨.intervene next n a u, f⟩) (L ⟨.intervene next n z u, f⟩) := by
  apply sameTarget_lt law
  · exact (involves_wrap ..).mpr (.inl (.inl rfl))
  · simpa [involves_wrap, involves, hne, hrest] using hz

/-- Two original outsiders differ after just one of them has attempted to stop
    the basic act. Both now propose the very same way of sustaining that attempt. -/
theorem initiator_support (law : OneFixedLaw lt L) (m n : M) (c : C) (f : F)
    (a b z : A) (hba : b ≠ a) (hza : z ≠ a) (hzb : z ≠ b) :
    let t : Action A C M := selfAct c a
    let u := intervene .prevent m b t
    (¬ t.involves b) ∧ (¬ t.involves z) ∧
      lt (L ⟨.intervene .support n b u, f⟩) (L ⟨.intervene .support n z u, f⟩) := by
  refine ⟨by simp [involves, hba], by simp [involves, hza], ?_⟩
  apply sameTarget_lt law
  · exact Or.inl rfl
  · simp [involves, hza, hzb]

/-- Fix the intervener and exchange the name on the single-person target. -/
theorem sameActor_self_lt (law : OneFixedLaw lt L) (k : Kind) (m : M) (f : F)
    (c : C) (a b : A) (h : a ≠ b) :
    lt (L ⟨.intervene k m a (.selfAct c a), f⟩) (L ⟨.intervene k m a (.selfAct c b), f⟩) := by
  exact law ⟨.intro k m f (.selfActs c a b) (.inl rfl) (by simp [involves, h]), .inl rfl⟩

/-- On a totally comparable scale, even actor-specific interventions cannot
    all preserve the ordering of their targets. One crossed pair suffices. -/
theorem not_all_interventions_monotone (law : OneFixedLaw lt L) (le : V → V → Prop)
    (total : ∀ x y, le x y ∨ le y x) (strict : ∀ {x y}, lt x y → ¬ le y x)
    (k : Kind) (m : M) (f : F) (c : C) (a b : A) (hne : a ≠ b) :
    ¬ (∀ (who : A) (t u : Action A C M), le (L ⟨t, f⟩) (L ⟨u, f⟩) →
      le (L ⟨.intervene k m who t, f⟩) (L ⟨.intervene k m who u, f⟩)) := by
  intro mono
  rcases total (L ⟨.selfAct c a, f⟩) (L ⟨.selfAct c b, f⟩) with hab | hba
  · exact strict (sameActor_self_lt law k m f c b a hne.symm) (mono b _ _ hab)
  · exact strict (sameActor_self_lt law k m f c a b hne) (mono a _ _ hba)

theorem no_fixed_additive_cost {score : Case A C M F → Nat} (law : OneFixedLaw (· < ·) score)
    (k : Kind) (m : M) (f : F) (c : C) (a b : A) (hne : a ≠ b) :
    ¬ ∃ cost : A → Nat, ∀ (who : A) (t : Action A C M),
      score ⟨.intervene k m who t, f⟩ = score ⟨t, f⟩ + cost who := by
  rintro ⟨cost, h⟩
  apply not_all_interventions_monotone law (· ≤ ·) Nat.le_total
    (fun hlt => Nat.not_le_of_lt hlt) k m f c a b hne
  intro who t u htu
  rw [h who t, h who u]
  exact Nat.add_le_add_right htu _

end EthicsIR
