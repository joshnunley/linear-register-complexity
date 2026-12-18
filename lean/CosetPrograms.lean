import Offsets

/-! Static side information. Translate a single optimal linear program
to disjoint cosets, each detectable from the initial state. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

variable {F : W →ₗ[K] W} {S B : Type} [Nonempty S]
open scoped Classical

theorem labels (hl : L ≤ valid w T A) (hm : M ≤ valid w T A)
    (hi : (blind w T A ⊔ L) ⊓ M = ⊥) (t : B ↪ M) (enc : B ↪ S) :
    ∃ a : W → S, ∀ i v, v ∈ L → a (T ((t i).val + v)) = enc i := by
  have he (y : W) : ∃ s, ∀ i v, v ∈ L → T ((t i).val + v) = y → s = enc i := by
    by_cases h : ∃ i v, v ∈ L ∧ T ((t i).val + v) = y
    · obtain ⟨i,v,hv,rfl⟩ := h
      refine ⟨enc i,fun j z hz e => ?_⟩
      have eq := distinguish hl hm hi (t j).property (t i).property hz hv e
      exact congrArg enc (t.injective (Subtype.ext eq)).symm
    exact ⟨Classical.arbitrary S,fun i v hv e => False.elim (h ⟨i,v,hv,e⟩)⟩
  choose a ha using he
  exact ⟨a,fun i v hv => ha _ i v hv rfl⟩

theorem translated (hf : linear w F) (hl : L = (A - F.comp T).ker)
    (hm : M ≤ valid w T A) (hi : (blind w T A ⊔ L) ⊓ M = ⊥) (t : B ↪ M) (enc : B ↪ S) :
    ∃ P, fixed S w P ∧ ∃ e : B × L → correct T A P, Function.Injective e := by
  have hL : L ≤ valid w T A := hl.symm ▸ error_inside hf T A
  obtain ⟨a,ha⟩ := labels hL hm hi t enc
  let decode : S → M := Function.extend enc t (fun _ => 0)
  have hd (i : B) : decode (enc i) = t i := enc.injective.extend_apply _ _ _
  let f (s : S) (y : W) := F (y - T (decode s).val) + A (decode s).val
  have hp (s : S) : program w (f s) :=
    translate (forget hf) (a := T (decode s).val) (b := A (decode s).val)
      (hm (decode s).property)
  let P (y : W) := f (a y) y
  have hit (i : B) (v : L) : P (T ((t i).val + v.val)) = A ((t i).val + v.val) := by
    have he : A v.val = F (T v.val) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp ((le_of_eq hl : L ≤ (A - F.comp T).ker) v.property))
    unfold P f
    rw [ha i _ v.property,hd,map_add,add_sub_cancel_left,map_add,he,add_comm]
  refine ⟨P,⟨a,f,hp,fun _ => rfl⟩,fun p => ⟨_,hit p.1 p.2⟩,?_⟩
  rintro ⟨i,v⟩ ⟨j,z⟩ he
  have eq : (t i).val + v.val = (t j).val + z.val := congrArg Subtype.val he
  have hi' : i = j := t.injective (Subtype.ext
    (distinguish hL hm hi (t i).property (t j).property v.property z.property (congrArg T eq)))
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))

variable [FiniteDimensional K W] [FiniteDimensional K V]

theorem complement_size (hf : linear w F) (hl : L = (A - F.comp T).ker)
    (he : finrank K (A - F.comp T).range = distance w T A) :
    ∃ M : Submodule K V, M ≤ valid w T A ∧ (blind w T A ⊔ L) ⊓ M = ⊥ ∧
      finrank K M = excess w T A - initialLoss w T A := by
  have hL : L ≤ valid w T A := hl.symm ▸ error_inside hf T A
  have hb : blind w T A ≤ valid w T A := by rw [blind_eq]; exact inf_le_left
  obtain ⟨M,hm,h₁,h₂⟩ := relative_complement (sup_le hb hL)
  refine ⟨M,hm,h₂,?_⟩
  have h₃ := (blind w T A ⊔ L : Submodule K V).finrank_sup_add_finrank_inf_eq M
  rw [h₁,h₂,finrank_bot] at h₃
  have hr := (blind w T A).finrank_sup_add_finrank_inf_eq L
  have hi : finrank K ((blind w T A).map A) = initialLoss w T A := by
    rw [blind,image_hidden,initialLoss]
  have hn := rank_on A (blind w T A)
  have hx : blind w T A ⊓ L = blind w T A ⊓ A.ker := by rw [hl,blind_overlap]
  rw [hx] at hr
  have hs := size_formula w T A
  have hq := (A - F.comp T).finrank_range_add_finrank_ker
  rw [he,← hl] at hq
  omega

end Schedule
#print axioms Schedule.translated
#print axioms Schedule.complement_size
