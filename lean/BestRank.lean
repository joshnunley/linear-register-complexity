import Agreement

/-! No linear program can have smaller error rank. Intersect each
cut's hidden inputs with the actual agreement space and use the
dimension formula inside the writable inputs. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}

variable {F : W →ₗ[K] W}

lemma error_inside (h : linear w F) (T A : V →ₗ[K] W) :
    (A - F.comp T).ker ≤ valid w T A := by
  intro x hx
  have he : A x = F (T x) := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  change A x - T x ∈ space w
  rw [he]
  exact moves (forget h) (T x)

lemma agree_exact (h : linear w F) (hl : L ≤ (A - F.comp T).ker) :
    realizes w (T.comp L.subtype) (A.comp L.subtype) := by
  refine ⟨F,h,?_⟩
  ext x
  exact (sub_eq_zero.mp (LinearMap.mem_ker.mp (hl x.property))).symm

variable [FiniteDimensional K W] [FiniteDimensional K V]

lemma every_cut (h : linear w F) (hl : L ≤ (A - F.comp T).ker) :
    bound w T A (finrank K (valid w T A) - finrank K L) := by
  rintro p s rfl
  have hs := (necessary (agree_exact h hl)).2 p s rfl
  unfold test at hs
  rw [restricted] at hs
  rw [← image_hidden]
  have hm := hidden_le T A p s
  have hg := image_growth A (inf_le_left :
    hidden T A (space p) (space s) ⊓ L ≤ hidden T A (space p) (space s))
  have hi := (hidden T A (space p) (space s)).finrank_sup_add_finrank_inf_eq L
  have hd := finrank_mono (sup_le hm (hl.trans (error_inside h T A)))
  omega

theorem loss_le (h : linear w F) (T A : V →ₗ[K] W) :
    distance w T A ≤ finrank K (A - F.comp T).range := by
  have hc := least (every_cut h (le_refl (A - F.comp T).ker))
  have ha := finrank_mono (error_inside h T A)
  have hv := (valid w T A).finrank_le
  have hr := (A - F.comp T).finrank_range_add_finrank_ker
  unfold distance
  omega

theorem best_rank (w : Word K W) (T A : V →ₗ[K] W) :
    IsLeast {r | ∃ F, linear w F ∧ finrank K (A - F.comp T).range = r} (distance w T A) := by
  obtain ⟨F,hF,he⟩ := attainable w T A
  refine ⟨⟨F,hF,le_antisymm he (loss_le hF T A)⟩,?_⟩
  rintro _ ⟨G,hG,rfl⟩
  exact loss_le hG T A

theorem excess_le (w : Word K W) (T A : V →ₗ[K] W) :
    excess w T A ≤ finrank K (valid w T A) := by
  obtain ⟨F,hF,_⟩ := attainable w T A
  exact (least (every_cut hF (le_refl (A - F.comp T).ker))).trans (Nat.sub_le _ _)

lemma size_formula (w : Word K W) (T A : V →ₗ[K] W) :
    (finrank K V - distance w T A) + excess w T A = finrank K (valid w T A) := by
  have he := excess_le w T A
  have hv := (valid w T A).finrank_le
  unfold distance
  omega

end Schedule
#print axioms Schedule.best_rank
#print axioms Schedule.size_formula
