import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! All functions read only the current state. A slot may add any vector
in its prescribed subspace of W. The input itself lives in a separate V. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

abbrev Word (K W : Type) [Field K] [AddCommGroup W] [Module K W] := List (Submodule K W)

def space : Word K W → Submodule K W
  | [] => ⊥
  | U :: w => U ⊔ space w

@[simp] lemma space_nil : space ([] : Word K W) = ⊥ := rfl
@[simp] lemma space_cons (U : Submodule K W) (w : Word K W) : space (U :: w) = U ⊔ space w := rfl

lemma join (p s : Word K W) : space (p ++ s) = space p ⊔ space s := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih,sup_assoc]

def legal (U : Submodule K W) (f : W → W) := ∀ x, f x - x ∈ U

def program : Word K W → (W → W) → Prop
  | [], F => F = id
  | U :: w, F => ∃ f g, legal U f ∧ program w g ∧ F = g ∘ f

def linear : Word K W → (W →ₗ[K] W) → Prop
  | [], F => F = LinearMap.id
  | U :: w, F => ∃ f g : W →ₗ[K] W, legal U f ∧ linear w g ∧ F = g.comp f

def realizes (w : Word K W) (T A : V →ₗ[K] W) :=
  ∃ F, linear w F ∧ F.comp T = A

def demand (T A : V →ₗ[K] W) (X Y : Submodule K W) := (X.comap T).map A ⊓ Y

def test (T A : V →ₗ[K] W) (X Y : Submodule K W) :=
  finrank K (demand T A X Y) ≤ finrank K (X ⊓ Y : Submodule K W)

def fits (w : Word K W) (T A : V →ₗ[K] W) :=
  (∀ x, A x - T x ∈ space w) ∧
    ∀ p s, p ++ s = w → test T A (space p) (space s)

variable {w : Word K W} {F : W →ₗ[K] W} {P : W → W}

theorem forget (h : linear w F) : program w F := by
  induction w generalizing F with
  | nil => rw [linear] at h; subst F; rfl
  | cons U w ih =>
    rw [linear] at h
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    exact ⟨f,g,hf,ih hg,rfl⟩

lemma moves (h : program w P) : legal (space w) P := by
  induction w generalizing P with
  | nil => rw [program] at h; subst P; intro x; simp
  | cons U w ih =>
    rw [program] at h
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    intro x
    exact mem_sup.mpr ⟨_,hf x,_,ih hg (f x),by simp [sub_add_sub_cancel']⟩

lemma split (p s : Word K W) (h : program (p ++ s) P) :
    ∃ f g, program p f ∧ program s g ∧ P = g ∘ f := by
  induction p generalizing P with
  | nil => exact ⟨id,P,rfl,h,rfl⟩
  | cons U p ih =>
    rw [List.cons_append,program] at h
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    obtain ⟨r,t,hr,ht,rfl⟩ := ih hg
    exact ⟨r ∘ f,t,⟨f,r,hf,hr,rfl⟩,ht,rfl⟩

lemma linear_split (p s : Word K W) (h : linear (p ++ s) F) :
    ∃ f g, linear p f ∧ linear s g ∧ F = g.comp f := by
  induction p generalizing F with
  | nil => exact ⟨LinearMap.id,F,rfl,h,rfl⟩
  | cons U p ih =>
    rw [List.cons_append,linear] at h
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    obtain ⟨r,t,hr,ht,rfl⟩ := ih hg
    exact ⟨r.comp f,t,⟨f,r,hf,hr,rfl⟩,ht,rfl⟩

end Schedule
#print axioms Schedule.moves
#print axioms Schedule.linear_split
