import RegisterFast

/-! Prescribed interleavings for a product of two linear permutations.
For each cut, the prescriptions on the two coordinate blocks are
independent. Projecting a word retains each block's necessary tests. -/
noncomputable section
namespace RegisterFast
open scoped Classical
variable {ι κ K : Type} [Field K]


def block {α : Type} (g : State ι α → State ι α) (h : State κ α → State κ α)
    (x : State (ι ⊕ κ) α) : State (ι ⊕ κ) α :=
  Sum.elim (g (x ∘ Sum.inl)) (h (x ∘ Sum.inr))

def both (A : Auto ι K) (B : Auto κ K) : Auto (ι ⊕ κ) K where
  toFun := block A B
  invFun := block A.symm B.symm
  left_inv x := by
    ext i
    cases i with
    | inl i => exact congrFun (A.symm_apply_apply (x ∘ Sum.inl)) i
    | inr i => exact congrFun (B.symm_apply_apply (x ∘ Sum.inr)) i
  right_inv x := by
    ext i
    cases i with
    | inl i => exact congrFun (A.apply_symm_apply (x ∘ Sum.inl)) i
    | inr i => exact congrFun (B.apply_symm_apply (x ∘ Sum.inr)) i
  map_add' x y := by
    ext i
    cases i with
    | inl i => exact congrFun (map_add A (x ∘ Sum.inl) (y ∘ Sum.inl)) i
    | inr i => exact congrFun (map_add B (x ∘ Sum.inr) (y ∘ Sum.inr)) i
  map_smul' c x := by
    ext i
    cases i with
    | inl i => exact congrFun (map_smul A c (x ∘ Sum.inl)) i
    | inr i => exact congrFun (map_smul B c (x ∘ Sum.inr)) i

def left (w : List (ι ⊕ κ)) := w.filterMap Sum.getLeft?
def right (w : List (ι ⊕ κ)) := w.filterMap Sum.getRight?

lemma lengths (w : List (ι ⊕ κ)) :
    (left w).length + (right w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold left right at *
    cases i <;> simp [List.filterMap_cons] <;> omega

lemma in_left (w : List (ι ⊕ κ)) (i : ι) : i ∈ left w ↔ Sum.inl i ∈ w := by
  rw [left,List.mem_filterMap]
  constructor
  · rintro ⟨(a|b),h,e⟩
    · simpa [show a = i from Option.some.inj e] using h
    · cases e
  · exact fun h => ⟨_,h,rfl⟩

lemma in_right (w : List (ι ⊕ κ)) (i : κ) : i ∈ right w ↔ Sum.inr i ∈ w := by
  rw [right,List.mem_filterMap]
  constructor
  · rintro ⟨(a|b),h,e⟩
    · cases e
    · simpa [show b = i from Option.some.inj e] using h
  · exact fun h => ⟨_,h,rfl⟩

lemma prescriptions {α : Type} [Zero α] (g : State ι α → State ι α)
    (h : State κ α → State κ α) (w : List (ι ⊕ κ)) :
    Fits id (block g h) w ↔ Fits id g (left w) ∧ Fits id h (right w) := by
  constructor
  · intro hx
    constructor
    · intro p s he y
      obtain ⟨a,b,rfl,rfl,rfl⟩ := List.filterMap_eq_append_iff.mp he.symm
      obtain ⟨x,ht,hg⟩ := hx a b rfl (Sum.elim y 0)
      exact ⟨x ∘ Sum.inl,fun j hj => ht (.inl j) (mt (in_left _ _).mpr hj),
        fun j hj => hg (.inl j) (mt (in_left _ _).mpr hj)⟩
    · intro p s he y
      obtain ⟨a,b,rfl,rfl,rfl⟩ := List.filterMap_eq_append_iff.mp he.symm
      obtain ⟨x,ht,hh⟩ := hx a b rfl (Sum.elim 0 y)
      exact ⟨x ∘ Sum.inr,fun j hj => ht (.inr j) (mt (in_right _ _).mpr hj),
        fun j hj => hh (.inr j) (mt (in_right _ _).mpr hj)⟩
  · rintro ⟨hg,hh⟩ p s rfl y
    obtain ⟨x,hx,hx'⟩ := hg (left p) (left s) List.filterMap_append.symm (y ∘ Sum.inl)
    obtain ⟨z,hz,hz'⟩ := hh (right p) (right s) List.filterMap_append.symm (y ∘ Sum.inr)
    refine ⟨Sum.elim x z,?_,?_⟩
    · rintro (j|j) hj
      · exact hx j (mt (in_left _ _).mp hj)
      · exact hz j (mt (in_right _ _).mp hj)
    · rintro (j|j) hj
      · exact hx' j (mt (in_left _ _).mp hj)
      · exact hz' j (mt (in_right _ _).mp hj)

variable [Finite ι] [Finite κ]

theorem realizes_iff (A : Auto ι K) (w : List ι) :
    Run Write w id A ↔ Fits id A w := by
  refine ⟨fun h => necessary h Function.surjective_id,?_⟩
  intro h
  exact (same_schedule A w).mpr (sufficient (LinearEquiv.refl K _) A w h)

theorem shuffle (A : Auto ι K) (B : Auto κ K) (w : List (ι ⊕ κ)) :
    Run Write w id (both A B) ↔ Run Write (left w) id A ∧ Run Write (right w) id B := by
  rw [realizes_iff,realizes_iff,realizes_iff]
  exact prescriptions A B w

end RegisterFast
#print axioms RegisterFast.shuffle
