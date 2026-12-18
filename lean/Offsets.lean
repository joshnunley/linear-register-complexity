import AlphabetUpper

/-! Affine translations of a program and a complement argument for
choosing disjoint translates visible from the initial state. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}


theorem translate {P : W → W} (h : program w P) {a b : W} (hb : b - a ∈ space w) :
    program w (fun x => P (x - a) + b) := by
  induction w generalizing a P with
  | nil =>
    rw [program] at h ⊢
    have hh : b = a := sub_eq_zero.mp (by simpa using hb)
    funext z
    simp [h,hh]
  | cons U w ih =>
    rw [program] at h ⊢
    obtain ⟨f,g,hf,hg,rfl⟩ := h
    obtain ⟨x,hx,y,hy,he⟩ := mem_sup.mp hb
    let c := a + x
    have hc : b - c ∈ space w := by
      unfold c
      rwa [← sub_sub,← he,add_sub_cancel_left]
    refine ⟨fun z => f (z-a) + c,_,?_,ih hg hc,?_⟩
    · intro z
      have h₁ := U.add_mem (hf (z-a)) hx
      simpa [c,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using h₁
    · funext z
      simp

lemma relative_complement (hl : L ≤ M) :
    ∃ Q : Submodule K V, Q ≤ M ∧ L ⊔ Q = M ∧ L ⊓ Q = ⊥ := by
  obtain ⟨B,hB⟩ := L.exists_isCompl
  refine ⟨B ⊓ M,inf_le_right,?_,?_⟩
  · rw [← sup_inf_assoc_of_le _ hl,hB.sup_eq_top,top_inf_eq]
  · rw [← inf_assoc,hB.inf_eq_bot,bot_inf_eq]

def blind (w : Word K W) (T A : V →ₗ[K] W) := hidden T A ⊥ (space w)

lemma blind_eq (w : Word K W) (T A : V →ₗ[K] W) :
    blind w T A = valid w T A ⊓ T.ker := by
  ext x
  change (T x ∈ (⊥ : Submodule K W) ∧ A x ∈ space w) ↔
    A x - T x ∈ space w ∧ T x = 0
  rw [mem_bot]
  exact ⟨fun h => ⟨by simpa [h.1] using h.2,h.1⟩,fun h => ⟨h.2,by simpa [h.2] using h.1⟩⟩

variable {F : W →ₗ[K] W}
lemma blind_overlap (w : Word K W) (T A : V →ₗ[K] W) (F : W →ₗ[K] W) :
    blind w T A ⊓ (A - F.comp T).ker = blind w T A ⊓ A.ker := by
  ext x
  simp only [mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply]
  refine and_congr_right fun h => ?_
  have hx : T x = 0 := (blind_eq w T A ▸ h).2
  rw [hx,map_zero,sub_zero]

lemma distinguish (hl : L ≤ valid w T A) (hm : M ≤ valid w T A)
    (hi : (blind w T A ⊔ L) ⊓ M = ⊥)
    {x y v z : V} (hx : x ∈ M) (hy : y ∈ M) (hv : v ∈ L) (hz : z ∈ L)
    (h : T (x + v) = T (y + z)) : x = y := by
  let D := valid w T A
  have hh : (x + v) - (y + z) ∈ blind w T A := by
    rw [blind_eq]
    exact ⟨D.sub_mem (D.add_mem (hm hx) (hl hv)) (D.add_mem (hm hy) (hl hz)),
      LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])⟩
  have ht : x-y ∈ (blind w T A ⊔ L) ⊓ M := by
    refine ⟨mem_sup.mpr ⟨_,hh,_,L.sub_mem hz hv,?_⟩,M.sub_mem hx hy⟩
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  rw [hi,mem_bot,sub_eq_zero] at ht
  exact ht

end Schedule
#print axioms Schedule.translate
#print axioms Schedule.distinguish
