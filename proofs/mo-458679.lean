import OMAStatements.S_mo_458679
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_458679 Finset
namespace Marked
variable {μ : Shape} {p r : ℕ}

@[simp] lemma corner : r ∈ corners μ ↔ μ (r+1) < μ r := by
  simp only [corners,mem_filter,Finsupp.mem_support_iff]
  omega

@[simp] lemma place : p+1 ∈ places μ ↔ μ (p+1) < μ p := by
  simp [places]

@[simp] lemma place_zero : 0 ∈ places μ := by simp [places]

@[simp] lemma up_val (μ : Shape) (p i : ℕ) : up μ p i = μ i + if p = i then 1 else 0 := by
  simp [up,Finsupp.single_apply]

@[simp] lemma down_val (μ : Shape) (p i : ℕ) : down μ p i = μ i - if p = i then 1 else 0 := by
  simp [down,Finsupp.single_apply]


lemma self_up (h : diagram μ) (p : ℕ) : p ∈ corners (up μ p) := by
  have := h p
  simp
  omega

lemma down_shape (h : diagram μ) (hr : r ∈ corners μ) : diagram (down μ r) := by
  rw [corner] at hr
  intro i
  have := h i
  simp only [down_val]
  split_ifs <;> subst_vars <;> omega

lemma self_down (h : diagram μ) (hr : r ∈ corners μ) : r ∈ places (down μ r) := by
  rw [corner] at hr
  cases r with
  | zero => simp
  | succ i =>
    have := h i
    simp
    omega

lemma remove_add (μ : Shape) (p : ℕ) : down (up μ p) p = μ := by
  ext i
  simp

lemma add_remove (hr : r ∈ corners μ) : up (down μ r) r = μ := by
  rw [corner] at hr
  ext i
  simp only [up_val,down_val]
  split_ifs <;> subst_vars <;> omega

lemma commute (μ : Shape) (hne : p ≠ r) : down (up μ p) r = up (down μ r) p := by
  ext i
  simp only [up_val,down_val]
  split_ifs <;> omega

lemma swap : (p ∈ places μ ∧ r ∈ (corners (up μ p)).erase p) ↔
    (r ∈ corners μ ∧ p ∈ (places (down μ r)).erase r) := by
  cases p with
  | zero =>
    cases r <;> simp
  | succ i =>
    simp only [mem_erase,place,corner,up_val,down_val]
    split_ifs <;> subst_vars <;> omega

lemma swap_sum (μ : Shape) (G : ℕ → ℕ → ℕ) :
    (∑ p ∈ places μ, ∑ r ∈ (corners (up μ p)).erase p, G p r) =
    ∑ r ∈ corners μ, ∑ p ∈ (places (down μ r)).erase r, G p r := by
  rw [sum_sigma',sum_sigma']
  apply sum_bij' (fun a _ => ⟨a.2,a.1⟩) (fun a _ => ⟨a.2,a.1⟩)
  case hi =>
    intro a ha
    simp only [mem_sigma] at ha ⊢
    exact (swap (p := a.1) (r := a.2) (μ := μ)).mp ha
  case hj =>
    intro a ha
    simp only [mem_sigma] at ha ⊢
    exact (swap (p := a.2) (r := a.1) (μ := μ)).mpr ha
  all_goals intros; rfl

lemma split_places (μ : Shape) (f : ℕ → ℕ) :
    ∑ p ∈ places μ, f p = f 0 + ∑ r ∈ corners μ, f (r+1) := by
  unfold places
  rw [sum_insert (by simp),sum_image]
  exact Nat.succ_injective.injOn


noncomputable def block (n : ℕ) (μ : Shape) (F : Test) :=
  ∑ p ∈ places μ, tableaux n (up μ p) (F p)

lemma separate (n : ℕ) (μ : Shape) (F : Test) (h : diagram μ) :
    enlarged n μ F = tableaux n μ (fun w => F 0 (0::w)) +
      ∑ r ∈ corners μ, block n (down μ r) (pull r F) := by
  let G := fun p r => tableaux n (down (up μ p) r) (fun w => F p (r::w))
  have h1 (p : ℕ) : tableaux (n+1) (up μ p) (F p) =
      G p p + ∑ r ∈ (corners (up μ p)).erase p, G p r :=
    (add_sum_erase _ (G p) (self_up h p)).symm
  have h2 (r : ℕ) (hr : r ∈ corners μ) :
      G (r+1) (r+1) + ∑ p ∈ (places (down μ r)).erase r, G p r =
        block n (down μ r) (pull r F) := by
    unfold block
    rw [← add_sum_erase _ _ (self_down h hr)]
    congr 1
    · unfold pull
      simp only [G,remove_add,row,mark,if_true,add_remove hr]
    apply sum_congr rfl
    intro p hp
    have hn := (mem_erase.mp hp).1
    unfold pull
    simp only [G,commute μ hn,row,mark,if_neg hn]
  unfold enlarged
  simp_rw [h1]
  rw [sum_add_distrib,split_places μ (fun p => G p p),swap_sum μ G,add_assoc,
    ← sum_add_distrib]
  have hz : G 0 0 = tableaux n μ (fun w => F 0 (0::w)) := by simp [G,remove_add]
  rw [hz,sum_congr (s₁ := corners μ) rfl h2]

lemma tab_add (n : ℕ) (μ : Shape) (f g : Word → ℕ) :
    tableaux n μ (fun w => f w + g w) = tableaux n μ f + tableaux n μ g := by
  induction n generalizing μ f g with
  | zero => simp only [tableaux]; split <;> simp
  | succ n ih =>
    simp only [tableaux,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact ih _ (fun w => f (i::w)) (fun w => g (i::w))

lemma block_zero (μ : Shape) (F : Test) : block 0 μ F = 0 := by
  apply sum_eq_zero
  intro p _
  have hn : up μ p ≠ 0 := by
    intro he
    have h := DFunLike.congr_fun he p
    simp at h
  simp [tableaux,hn]

lemma insertion (n : ℕ) (μ : Shape) (F : Test) (h : diagram μ) :
    enlarged n μ F = tableaux n μ (fun w => trials w F) := by
  induction n generalizing μ F with
  | zero =>
    rw [separate _ _ _ h]
    simp [block_zero,tableaux,trials,older]
  | succ n ih =>
    rw [separate _ _ _ h]
    unfold trials
    rw [tab_add _ _ (fun w => F 0 (0::w)) (fun w => older w F)]
    congr 1
    rw [tableaux]
    apply sum_congr rfl
    intro r hr
    exact ih (down μ r) (pull r F) (down_shape h hr)


lemma lift_rise (w u : Word) (r p i : ℕ) :
    rise (row r p :: u) (row i (mark r p)) = rise (r::w) i := by
  simp only [rise,row,mark]
  split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega

lemma start_major (r : ℕ) (w : Word) :
    major (row r 0 :: 0 :: w) = major w + (w.length+1) := by
  have hp : 0 < row r 0 := by unfold row; split <;> omega
  have hn : rise w 0 = false := by cases w <;> simp [rise]
  simp only [major,hn]
  simp [rise,hp]

lemma old_interval (w : Word) (F : Test) (f : ℕ → ℕ)
    (h : ∀ p u, u.length = w.length+1 → (∀ i, rise u (row i p) = rise w i) →
      F p u = f (major u)) :
    older w F = ∑ j ∈ range w.length, f (major w + (j+1)) := by
  induction w generalizing F f with
  | nil => simp [older]
  | cons r w ih =>
    let a := if rise w r then w.length+1 else 0
    have t : older w (pull r F) =
        ∑ j ∈ range w.length, f (major w + (j+1) + a) := by
      apply ih (pull r F) (fun k => f (k+a))
      intro p u hu hr
      unfold pull
      rw [h _ _ (by simp [hu]) (lift_rise w u r p)]
      rw [major,hr r,hu]
    have y : pull r F 0 (0::w) = f (major w + (w.length+1)) := by
      unfold pull
      rw [h _ _ (by simp) (lift_rise w (0::w) r 0),start_major]
    rw [older,t,y,List.length_cons,major]
    unfold a
    cases e : rise w r
    · simp only [Bool.false_eq_true,if_false,add_zero]
      rw [sum_range_succ,add_comm]
    simp only [if_true]
    rw [sum_range_succ',add_comm]
    congr 1
    · apply sum_congr rfl
      intro j _
      congr 1
      omega

lemma interval (w : Word) (f : ℕ → ℕ) :
    trials w (fun _ u => f (major u)) =
    ∑ j ∈ range (w.length+1), f (major w + j) := by
  have hn : rise w 0 = false := by cases w <;> simp [rise]
  rw [trials,old_interval w _ f (by intros; rfl),sum_range_succ',add_comm]
  simp [major,hn]


lemma one (w : Word) (r : ℕ) (hr : r ≤ w.length) :
    trials w (residue w.length r) = 1 := by
  let n := w.length+1
  let g := fun j => (major w+j) % n
  let f := fun t : ℕ => if t = r then 1 else 0
  have hinj : Set.InjOn g (range n : Finset ℕ) := by
    intro i hi j hj hij
    have h := Nat.ModEq.add_left_cancel' (n := n) (major w) (a := i) (b := j) hij
    change i % n = j % n at h
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at h
  have he : (range n).image g = range n := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
    rw [card_image_of_injOn hinj]
  change trials w (fun _ u => f (major u % n)) = 1
  rw [interval w (fun t => f (t % n))]
  change ∑ i ∈ range n, f (g i) = 1
  rw [← sum_image hinj,he]
  have h : r < n := Nat.lt_succ_of_le hr
  simp [f,h]

lemma tab_congr (n : ℕ) (μ : Shape) (f g : Word → ℕ)
    (h : ∀ w : Word, w.length = n → f w = g w) :
    tableaux n μ f = tableaux n μ g := by
  induction n generalizing μ f g with
  | zero => simp only [tableaux,h [] rfl]
  | succ n ih =>
    rw [tableaux,tableaux]
    apply sum_congr rfl
    intro i _
    apply ih
    intro w hw
    exact h (i::w) (by simp [hw])

lemma older_le (w : Word) (F G : Test) (h : ∀ p u, F p u ≤ G p u) :
    older w F ≤ older w G := by
  induction w generalizing F G with
  | nil => exact le_rfl
  | cons r w ih =>
    rw [older,older]
    exact Nat.add_le_add (h _ _) (ih (pull r F) (pull r G) fun _ _ => h _ _)

lemma restricted_le (w : Word) (n d r : ℕ) :
    trials w (firstRows n d r) ≤ trials w (residue n r) := by
  have h (p u) : firstRows n d r p u ≤ residue n r p u := by
    unfold firstRows
    split <;> simp
  exact Nat.add_le_add (h _ _) (older_le w _ _ h)

end Marked

theorem OMA.solution : type_of% @OMA.S_mo_458679.main := by
  refine ⟨Marked.insertion,Marked.interval,Marked.one,?_,?_⟩
  · intro n μ r hm hr
    rw [Marked.insertion n μ _ hm]
    apply Marked.tab_congr
    rintro w rfl
    exact Marked.one w r hr
  intro n μ d r hm hr
  rw [Marked.insertion n μ _ hm]
  apply Marked.tab_congr
  rintro w rfl
  have h := Marked.restricted_le w w.length d r
  rw [Marked.one w r hr] at h
  split <;> omega


