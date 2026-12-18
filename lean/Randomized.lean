import AlphabetOptimum

/-! Minimax for uniform random seeds. When the displacement is
writable everywhere, a random translate equalizes every input. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

open Finset
open scoped Classical

lemma count_as_sum {D : Type} [Fintype D] (p : D → Prop) :
    Nat.card {v // p v} = ∑ v, if p v then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]

variable {S : Type} [Finite S] [Nonempty S]
    [Finite K] [FiniteDimensional K V] [FiniteDimensional K W]

theorem equalize (S : Type) [Finite S] [Nonempty S] (hw : ∀ x, A x - T x ∈ space w) :
    ∃ P : V → W → W, (∀ v, fixed S w (P v)) ∧
      ∀ x, Nat.card {v // P v (T x) = A x} = bestCount S w T A := by
  obtain ⟨Q,⟨a,f,hf,he⟩,hc⟩ := alphabet_attained S w T A
  let P (v : V) (y : W) := Q (y - T v) + A v
  refine ⟨P,?_,?_⟩
  · intro v
    exact ⟨fun y => a (y - T v),fun i y => f i (y - T v) + A v,
      fun i => translate (hf i) (hw v),fun y => by simp [P,he]⟩
  · intro x
    let := Fintype.ofFinite K
    let : Finite V := Module.finite_of_finite K
    let := Fintype.ofFinite V
    unfold correct at hc
    rw [count_as_sum] at hc
    rw [count_as_sum,← hc, ← Equiv.sum_comp (Equiv.subLeft x)
      (fun z => if Q (T z) = A z then 1 else (0 : ℕ))]
    exact sum_congr rfl fun v _ => by simp [P,eq_sub_iff_add_eq]

omit [Nonempty S] in
theorem worst_input (T A : V →ₗ[K] W) {Ω : Type} [Fintype Ω]
    (P : Ω → W → W) (hp : ∀ i, dynamic S w (P i)) :
    ∃ x, Nat.card V * Nat.card {i // P i (T x) = A x} ≤
      Fintype.card Ω * bestCount S w T A := by
  let : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite V
  let g (x : V) (i : Ω) := if P i (T x) = A x then (1 : ℕ) else 0
  have h (i : Ω) : ∑ x, g x i ≤ bestCount S w T A := by
    have hh := dynamic_bound T A (hp i)
    unfold correct at hh
    rwa [count_as_sum] at hh
  let c := Fintype.card Ω * bestCount S w T A
  have ht : ∑ x, Nat.card V * (∑ i, g x i) ≤ ∑ _x : V, c := by
    rw [← mul_sum,sum_comm,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    apply Nat.mul_le_mul_left
    simpa [c] using sum_le_sum (s := univ) fun i _ => h i
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty ht
  exact ⟨x, by rwa [count_as_sum]⟩

omit [Finite S] [Nonempty S] [Finite K] [FiniteDimensional K V] [FiniteDimensional K W] in
theorem unwritable {S : Type} {x : V} (hx : A x - T x ∉ space w) {P : W → W}
    (h : dynamic S w P) : P (T x) ≠ A x := by
  have he := moves (dynamic_one h) (T x)
  rw [space_cons,space_nil,sup_bot_eq] at he
  exact fun e => hx (e ▸ he)

end Schedule
#print axioms Schedule.equalize
#print axioms Schedule.worst_input
#print axioms Schedule.unwritable
