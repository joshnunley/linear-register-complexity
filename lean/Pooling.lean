import Memory

/-! Two jobs with synchronized slots and unrestricted joint reads.
The shared excess is the maximum of the sum of signed deficits. -/
noncomputable section
namespace Schedule
open Submodule Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {V' W' : Type} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
abbrev Slots (K W W' : Type) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] := List (Submodule K W × Submodule K W')


def pool (l : Slots K W W') := l.map fun p => p.1.prod p.2

lemma space_pool (l : Slots K W W') :
    space (pool l) = (space (l.map Prod.fst)).prod (space (l.map Prod.snd)) := by
  induction l with
  | nil => exact prod_bot.symm
  | cons x l ih =>
    change x.1.prod x.2 ⊔ space (pool l) = _
    rw [ih,prod_sup_prod]
    rfl

def deficit (T A : V →ₗ[K] W) (p s : Word K W) : ℤ :=
  (finrank K (demand T A (space p) (space s)) : ℤ) -
    finrank K (space p ⊓ space s : Submodule K W)

variable (T A : V →ₗ[K] W) (T' A' : V' →ₗ[K] W')

lemma valid_pool (l : Slots K W W') :
    valid (pool l) (T.prodMap T') (A.prodMap A') =
      (valid (l.map Prod.fst) T A).prod (valid (l.map Prod.snd) T' A') := by
  unfold valid
  rw [space_pool]
  rfl

lemma demand_pool (p s : Slots K W W') :
    demand (T.prodMap T') (A.prodMap A') (space (pool p)) (space (pool s)) =
      (demand T A (space (p.map Prod.fst)) (space (s.map Prod.fst))).prod
        (demand T' A' (space (p.map Prod.snd)) (space (s.map Prod.snd))) := by
  rw [space_pool,space_pool]
  apply le_antisymm
  · rintro _ ⟨⟨⟨x,y⟩,hx,rfl⟩,hy⟩
    exact ⟨⟨⟨x,hx.1,rfl⟩,hy.1⟩,⟨⟨y,hx.2,rfl⟩,hy.2⟩⟩
  · rintro ⟨_,_⟩ ⟨⟨⟨x,hx,he⟩,hy⟩,⟨⟨z,hz,hf⟩,hw⟩⟩
    exact ⟨⟨(x,z),⟨hx,hz⟩,Prod.ext he hf⟩,hy,hw⟩

variable [FiniteDimensional K W] [FiniteDimensional K W']

lemma deficit_pool (p s : Slots K W W') :
    deficit (T.prodMap T') (A.prodMap A') (pool p) (pool s) =
      deficit T A (p.map Prod.fst) (s.map Prod.fst) +
      deficit T' A' (p.map Prod.snd) (s.map Prod.snd) := by
  unfold deficit
  rw [demand_pool,size_prod,space_pool,space_pool,prod_inf_prod,size_prod]
  omega

lemma deficit_le {w p s : Word K W} (he : p ++ s = w) :
    deficit T A p s ≤ excess w T A := by
  have h := worst w T A p s he
  unfold deficit
  omega

def joint (l : Slots K W W') : ℕ := excess (pool l) (T.prodMap T') (A.prodMap A')

theorem joint_max (l : Slots K W W') :
    IsGreatest {d : ℤ | ∃ p s, p ++ s = l ∧
      deficit T A (p.map Prod.fst) (s.map Prod.fst) +
      deficit T' A' (p.map Prod.snd) (s.map Prod.snd) = d}
        (joint T A T' A' l : ℤ) := by
  constructor
  · obtain ⟨p,s,he,hh⟩ := critical (pool l) (T.prodMap T') (A.prodMap A')
    obtain ⟨a,b,hl,rfl,rfl⟩ := List.map_eq_append_iff.mp he.symm
    refine ⟨a,b,hl.symm,?_⟩
    rw [← deficit_pool]
    unfold deficit joint
    change finrank K (demand _ _ (space (pool a)) (space (pool b))) = _ at hh
    rw [hh]
    unfold pool
    omega
  · rintro _ ⟨p,s,rfl,rfl⟩
    rw [← deficit_pool]
    exact deficit_le _ _ (List.map_append.symm)

theorem pooled_loss [FiniteDimensional K V] [FiniteDimensional K V'] (l : Slots K W W') :
    distance (pool l) (T.prodMap T') (A.prodMap A') =
      (finrank K V - finrank K (valid (l.map Prod.fst) T A)) +
      (finrank K V' - finrank K (valid (l.map Prod.snd) T' A')) + joint T A T' A' l := by
  rw [distance,valid_pool,size_prod,finrank_prod,joint]
  have h := (valid (l.map Prod.fst) T A).finrank_le
  have h' := (valid (l.map Prod.snd) T' A').finrank_le
  omega

theorem simultaneous_max (l : Slots K W W') :
    joint T A T' A' l = excess (l.map Prod.fst) T A + excess (l.map Prod.snd) T' A' ↔
      ∃ p s, p ++ s = l ∧
        deficit T A (p.map Prod.fst) (s.map Prod.fst) = excess (l.map Prod.fst) T A ∧
        deficit T' A' (p.map Prod.snd) (s.map Prod.snd) = excess (l.map Prod.snd) T' A' := by
  obtain ⟨⟨p,s,he,heq⟩,hmax⟩ := joint_max T A T' A' l
  have h₁ := deficit_le T A (show p.map Prod.fst ++ s.map Prod.fst = l.map Prod.fst by
    rw [← he,List.map_append])
  have h₂ := deficit_le T' A' (show p.map Prod.snd ++ s.map Prod.snd = l.map Prod.snd by
    rw [← he,List.map_append])
  constructor
  · exact fun _ => ⟨p,s,he,by omega,by omega⟩
  · rintro ⟨a,b,hab,ha,hb⟩
    have h₃ := hmax ⟨a,b,hab,rfl⟩
    omega

end Schedule
#print axioms Schedule.simultaneous_max
#print axioms Schedule.joint_max
#print axioms Schedule.pooled_loss
