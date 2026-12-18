import Shuffle

/-! Actual minima with nonidentity instructions. Existence is included
so the comparison of length budgets cannot be vacuous. -/
noncomputable section
namespace RegisterFast
open scoped Classical
variable {ι κ K : Type} [Field K]


lemma concat (v : List ι) (w : List κ) :
    left (v.map Sum.inl ++ w.map Sum.inr) = v ∧
    right (v.map Sum.inl ++ w.map Sum.inr) = w := by
  simp [left,right,List.filterMap_map, Function.comp_def]

variable [Finite ι] [Finite κ]

theorem exists_word (A : Auto ι K) :
    ∃ n : ℕ, ∃ w : List ι, w.length = n ∧ Run Write w id A := by
  let := Fintype.ofFinite ι
  let w := (Finset.univ : Finset ι).toList
  have hw (j : ι) : j ∈ w := Finset.mem_toList.mpr (Finset.mem_univ _)
  refine ⟨_,w ++ w,rfl,(realizes_iff A _).mpr ?_⟩
  intro p s he y
  rcases List.append_eq_append_iff.mp he with ⟨a,_,rfl⟩|⟨a,rfl,_⟩
  · exact ⟨y,fun _ _ => rfl,fun j h => (h (List.mem_append_right a (hw j))).elim⟩
  · exact ⟨A.symm y,fun j h => (h (List.mem_append_left _ (hw j))).elim,
      fun j _ => congrFun (A.apply_symm_apply y) j⟩

def cost (A : Auto ι K) := Nat.find (exists_word A)

theorem optimal (A : Auto ι K) :
    IsLeast {n | ∃ w : List ι, w.length = n ∧ Run Write w id A} (cost A) :=
  ⟨Nat.find_spec (exists_word A),fun _ h => Nat.find_min' (exists_word A) h⟩

theorem minimum (A : Auto ι K) :
    IsLeast {n | ∃ w : List ι, w.length = n ∧ Run (Active Write) w id A} (cost A) ∧
    IsLeast {n | ∃ w : List ι, w.length = n ∧ Run (Active LinearWrite) w id A} (cost A) := by
  have lower {v : List ι} (hv : Run (Active Write) v id A) : cost A ≤ v.length :=
    (optimal A).2 ⟨v,rfl,hv.weaken (fun _ _ hf => hf.1)⟩
  have incl {v : List ι} (hv : Run (Active LinearWrite) v id A) :
      Run (Active Write) v id A := hv.weaken fun _ _ hf => ⟨hf.1.1,hf.2⟩
  obtain ⟨w,hw,hr⟩ := (optimal A).1
  obtain ⟨v,hv,ht⟩ := ((same_schedule A w).mp hr).trim
  have he := le_antisymm (hv.length_le.trans_eq hw) (lower (incl ht))
  exact ⟨⟨⟨v,he,incl ht⟩,by rintro _ ⟨u,rfl,hu⟩; exact lower hu⟩,
    ⟨⟨v,he,ht⟩,by rintro _ ⟨u,rfl,hu⟩; exact lower (incl hu)⟩⟩

theorem additive (A : Auto ι K) (B : Auto κ K) :
    cost (both A B) = cost A + cost B := by
  apply le_antisymm
  · obtain ⟨v,hv,hr⟩ := (optimal A).1
    obtain ⟨w,hw,ht⟩ := (optimal B).1
    refine (optimal (both A B)).2 ⟨v.map Sum.inl ++ w.map Sum.inr,by simp [hv,hw],?_⟩
    rw [shuffle,(concat v w).1,(concat v w).2]
    exact ⟨hr,ht⟩
  · obtain ⟨w,hw,hr⟩ := (optimal (both A B)).1
    obtain ⟨ha,hb⟩ := (shuffle A B w).mp hr
    rw [← hw,← lengths]
    exact Nat.add_le_add ((optimal A).2 ⟨_,rfl,ha⟩) ((optimal B).2 ⟨_,rfl,hb⟩)

end RegisterFast
#print axioms RegisterFast.minimum
#print axioms RegisterFast.additive
