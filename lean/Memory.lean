import OptimalSuccess

/-! Give programs a scratch factor initialized at zero. A dedicated
first slot can fill it. In the last slot the machine may erase it.
During the original schedule allow writes to an arbitrary fixed part U
of this factor. The two extremes give read-only and dynamic scratch. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {T A : V →ₗ[K] W} {w : Word K W} {X Y : Submodule K W} {L M : Submodule K V}
variable {Z : Type} [AddCommGroup Z] [Module K Z]

def factors (X : Submodule K W) (U : Submodule K Z) :
    X.prod U ≃ₗ[K] X × U where
  toFun z := (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma size_prod [FiniteDimensional K W] [FiniteDimensional K Z]
    (X : Submodule K W) (U : Submodule K Z) :
    finrank K (X.prod U) = finrank K X + finrank K U :=
  (factors X U).finrank_eq.trans finrank_prod

def pad (Z : Type) [AddCommGroup Z] [Module K Z] (T : V →ₗ[K] W) : V →ₗ[K] W × Z :=
  T.prod 0

def port (K W Z : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z] :
    Submodule K (W × Z) := (⊥ : Submodule K W).prod ⊤

def middle (U : Submodule K Z) (w : Word K W) := w.map fun X => X.prod U

def memory (U : Submodule K Z) (w : Word K W) : Word K (W × Z) :=
  port K W Z :: (middle U w ++ [port K W Z])

variable (U : Submodule K Z)

lemma port_join (w : Word K W) :
    port K W Z ⊔ space (middle U w) = (space w).prod ⊤ := by
  induction w with
  | nil => simp [middle,port]
  | cons X w ih =>
    change port K W Z ⊔ (X.prod U ⊔ space (middle U w)) = _
    rw [sup_left_comm,ih,prod_sup_prod,sup_top_eq,space_cons]

lemma after (w : Word K W) :
    space (middle U w ++ [port K W Z]) = (space w).prod ⊤ := by
  rw [join,space_cons,space_nil,sup_bot_eq,sup_comm,port_join]

lemma total (w : Word K W) : space (memory U w) = (space w).prod ⊤ := by
  rw [memory,space_cons,after,port,prod_sup_prod,bot_sup_eq,sup_idem]

lemma memory_valid (w : Word K W) (T A : V →ₗ[K] W) :
    valid (memory U w) (pad Z T) (pad Z A) = valid w T A := by
  unfold valid
  rw [total]
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,mem_top⟩⟩

lemma demand_pad (T A : V →ₗ[K] W) (X Y : Submodule K W)
    (B C : Submodule K Z) :
    demand (pad Z T) (pad Z A) (X.prod B) (Y.prod C) = (demand T A X Y).prod ⊥ := by
  apply le_antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨⟨⟨x,hx.1,rfl⟩,hy.1⟩,zero_mem _⟩
  · rintro ⟨_,z⟩ ⟨⟨⟨x,hx,he⟩,hy⟩,hz⟩
    change z = 0 at hz
    refine ⟨⟨x,⟨hx,zero_mem _⟩,Prod.ext he hz.symm⟩,hy,?_⟩
    exact hz.symm ▸ C.zero_mem

theorem memory_cut {p s : Word K (W × Z)}
    (he : p ++ s = memory U w) :
    p = [] ∨ s = [] ∨ ∃ a b, a ++ b = w ∧
      space p = (space a).prod ⊤ ∧ space s = (space b).prod ⊤ := by
  rcases List.append_eq_cons_iff.mp he with h|⟨p',rfl,h'⟩
  · exact .inl h.1
  right
  change middle U w ++ [port K W Z] = p' ++ s at h'
  have move (q : Word K (W × Z)) (eq : middle U w = p' ++ q)
      (hs : s = q ++ [port K W Z]) :
      ∃ a b, a ++ b = w ∧ space (port K W Z :: p') = (space a).prod (⊤ : Submodule K Z) ∧
        space s = (space b).prod ⊤ := by
    obtain ⟨a,b,hw,hp,hq⟩ := List.map_eq_append_iff.mp eq
    rw [hs,← hp,← hq]
    exact ⟨a,b,hw.symm,port_join U a,after U b⟩
  rcases List.append_eq_append_iff.mp h'.symm with ⟨q,hq,hs⟩|⟨q,hq,hs⟩
  · exact .inr (move q hq hs)
  rcases List.append_eq_singleton_iff.mp hs.symm with ⟨rfl,rfl⟩|⟨_,hb⟩
  · rw [List.append_nil] at hq
    exact .inr (move [] (by rw [hq,List.append_nil]) rfl)
  exact .inl hb

end Schedule
#print axioms Schedule.memory_cut
