import Std

namespace EthicsIR

inductive Kind where
  | prevent | support
  deriving DecidableEq, Repr

/-- Targets of a basic act are role slots. The actor is recorded separately. -/
inductive Action (Agent Content Method : Type) where
  | basic (content : Content) (actor : Agent) (targets : List Agent)
  | intervene (kind : Kind) (method : Method) (actor : Agent)
      (target : Action Agent Content Method)
  deriving DecidableEq, Repr

namespace Action

variable {A C M : Type}

abbrev selfAct (c : C) (a : A) : Action A C M := .basic c a []
abbrev directed (c : C) (a b : A) : Action A C M := .basic c a [b]

def actor : Action A C M → A
  | .basic _ a _ | .intervene _ _ a _ => a

def inner? : Action A C M → Option (Action A C M)
  | .basic .. => none
  | .intervene _ _ _ t => some t

/-- The characteristic predicate of the finite set S(t). -/
def involves : Action A C M → A → Prop
  | .basic _ a bs, x => x = a ∨ x ∈ bs
  | .intervene _ _ a t, x => x = a ∨ t.involves x

instance decInvolves [DecidableEq A] (t : Action A C M) (x : A) : Decidable (t.involves x) :=
  match t with
  | .basic _ _ _ => inferInstanceAs (Decidable (_ ∨ _))
  | .intervene _ _ _ t =>
    letI := decInvolves t x
    inferInstanceAs (Decidable (_ ∨ _))

def depth : Action A C M → Nat
  | .basic .. => 0
  | .intervene _ _ _ t => t.depth + 1

def rename (r : A → A) : Action A C M → Action A C M
  | .basic c a bs => .basic c (r a) (bs.map r)
  | .intervene k m a t => .intervene k m (r a) (t.rename r)

@[simp] theorem rename_id (t : Action A C M) : t.rename id = t := by
  induction t <;> simp_all [rename]

@[simp] theorem depth_rename (r : A → A) (t : Action A C M) :
    (t.rename r).depth = t.depth := by
  induction t <;> simp_all [rename, depth]

/-- Outermost layer first. -/
structure Layer (A M : Type) where
  kind : Kind
  method : M
  actor : A

def wrap (layers : List (Layer A M)) (t : Action A C M) : Action A C M :=
  layers.foldr (fun l u => .intervene l.kind l.method l.actor u) t

theorem involves_wrap (layers : List (Layer A M)) (t : Action A C M) (x : A) :
    (wrap layers t).involves x ↔ t.involves x ∨ x ∈ layers.map Layer.actor := by
  induction layers with
  | nil => simp [wrap]
  | cons l ls ih =>
    change (x = l.actor ∨ (wrap ls t).involves x) ↔ _
    rw [ih]
    simp only [List.map_cons, List.mem_cons]
    exact or_left_comm

theorem double_prevent_ne (m n : M) (a b : A) (t : Action A C M) :
    intervene .prevent m a (intervene .prevent n b t) ≠ t := by
  intro h
  have hd := congrArg depth h
  simp [depth] at hd
  omega

end Action
end EthicsIR
