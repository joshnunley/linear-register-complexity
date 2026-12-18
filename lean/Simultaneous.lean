import RankOneWrites

/-! A simultaneous slot U = L + M may be replaced by L, M, L.
The new first cut uses only the kernel condition. For the other new
cut the suffix gains L inside the past span. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable {U M L : Submodule K W} {T A : V →ₗ[K] W} {w : Word K W}

lemma split_line (hu : U ≠ ⊥) :
    ∃ (u : W) (M : Submodule K W), u ≠ 0 ∧ M < U ∧ K ∙ u ⊔ M = U := by
  obtain ⟨u,hm,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨c,hc,_⟩ := separate (K := K) (X := ⊥) (x := u) (by simp [hn])
  let M := U ⊓ c.ker
  have hL := (span_singleton_le_iff_mem u U).mpr hm
  have h₁ : M < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have he : c u = 0 := (h hm).2
    exact zero_ne_one (he.symm.trans hc)
  refine ⟨u,M,hn,h₁,le_antisymm (sup_le hL h₁.le) ?_⟩
  intro z hz
  refine mem_sup.mpr ⟨c z • u,mem_span_singleton.mpr ⟨_,rfl⟩,z - c z • u,
    ⟨U.sub_mem hz (U.smul_mem _ hm),?_⟩,by simp⟩
  simp [LinearMap.mem_ker,hc]

lemma expanded (h : L ⊔ M = U) (w : Word K W) :
    space (L::M::L::w) = space (U::w) ∧ space (M::L::w) = space (U::w) := by
  subst U
  simp only [space_cons]
  constructor
  · rw [← sup_assoc M L, sup_comm M L,← sup_assoc L _ (space w),sup_left_idem]
  · rw [← sup_assoc M L, sup_comm M L]

lemma bundle (he : L ⊔ M = U) (h : realizes (L::M::L::w) T A) : realizes (U::w) T A := by
  obtain ⟨F,hF,ha⟩ := h
  obtain ⟨f,g,hf,hg,rfl⟩ := linear_split [L,M,L] w hF
  have hf' := moves (forget hf)
  rw [(expanded he []).1,space_cons,space_nil,sup_bot_eq] at hf'
  exact ⟨_,⟨f,g,hf',hg,rfl⟩,ha⟩

variable [FiniteDimensional K W]

lemma first_test (h : fits w T A) (hL : L ≤ space w) : test T A L (space w) := by
  obtain ⟨B,hB⟩ := factor (initial h)
  have hs : demand T A L (space w) ≤ L.map B := by
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩
    exact ⟨T x,hx,hB x⟩
  unfold test
  rw [inf_eq_left.mpr hL]
  exact (finrank_mono hs).trans (finrank_map_le B L)

theorem refine_slot (he : L ⊔ M = U) (h : fits (U::w) T A) : fits (L::M::L::w) T A := by
  have hl : L ≤ U := he ▸ le_sup_left
  obtain ⟨h₁,h₂⟩ := expanded he w
  refine ⟨by rw [h₁]; exact h.1,?_⟩
  rintro (_ | ⟨a,(_ | ⟨b,(_ | ⟨c,p⟩)⟩)⟩) s hs
  · change s = _ at hs
    rw [hs,h₁]
    exact h.2 [] _ rfl
  · obtain ⟨rfl,h'⟩ := List.cons.inj hs
    change s = _ at h'
    rw [h',h₂,space_cons,space_nil,sup_bot_eq]
    exact first_test h (le_trans hl le_sup_left)
  · obtain ⟨rfl,h'⟩ := List.cons.inj hs
    obtain ⟨rfl,h''⟩ := List.cons.inj h'
    change s = _ at h''
    have ht := h.2 [U] w rfl
    simp only [space_cons,space_nil,sup_bot_eq] at ht
    rw [h'']
    simp only [space_cons,space_nil,sup_bot_eq,he]
    apply grow_right le_sup_right ht
    rw [sup_comm a, sup_assoc,sup_eq_right.mpr hl]
  · obtain ⟨rfl,h'⟩ := List.cons.inj hs
    obtain ⟨rfl,h''⟩ := List.cons.inj h'
    obtain ⟨rfl,hp⟩ := List.cons.inj h''
    rw [(expanded he p).1]
    exact h.2 (U::p) s (congrArg (U :: ·) hp)

end Schedule
#print axioms Schedule.refine_slot
