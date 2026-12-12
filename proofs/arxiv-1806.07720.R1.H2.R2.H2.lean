import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

-- Step arxiv-1806.07720.R1.H2.R2.H2
-- Credit: @para1lel
/-
Use the diagonal-to-triangle construction suggested by @pRizz in the parent
reduction. Write d = k - 1. Distinguish the first private vertex of each blue
edge. Join successive distinguished vertices by a new edge, borrowing its d-1
other vertices from the preceding block. This completes a triangle with two
blue edges, so all four new edges must be red if there is no blue triangle.
The lower coloring is the one-exceptional-vertex version of the construction
in six_lower_bound from the first reduction.
-/
open OMA.S_arxiv_1806_07720

namespace LooseTransfer

private def edge {N : ℕ} (f : ℕ → Fin N) (d n i : ℕ) :=
  (Finset.range (d+1)).image (fun j => f ((i*d+j) % (d*n)))

private lemma lower (d N : ℕ) (hd : 2 ≤ d) (hN : N ≤ d*4) : ¬ RamseyProp (d+1) 4 3 N := by
  let col (e : Finset (Fin N)) : Bool := decide (∀ v ∈ e, v.val + 1 < N)
  intro h
  rcases h col with ⟨f, inj, red⟩ | ⟨f, inj, blue⟩
  · have small (v : Fin (d*4)) : (f v.val).val + 1 < N := by
      have hi : v.val / d < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        rw [Nat.mul_comm 4 d]; exact v.isLt)
      apply of_decide_eq_true (red _ hi) (f v.val)
      apply Finset.mem_image.mpr
      refine ⟨v.val % d, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))), ?_⟩
      change f ((v.val / d * d + v.val % d) % (d*4)) = f v.val
      rw [Nat.div_add_mod', Nat.mod_eq_of_lt v.isLt]
    let g (v : Fin (d*4)) : Fin (N-1) := ⟨(f v.val).val, by have := small v; omega⟩
    have hg : Function.Injective g := by
      intro x y e
      exact Fin.ext (inj x.isLt y.isLt (Fin.ext (congrArg (fun z : Fin (N-1) => z.val) e)))
    have hc := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hc
    omega
  · have hit (i : ℕ) (hi : i < 3) :
        ∃ j ≤ d, (f ((i*d+j) % (d*3))).val + 1 = N := by
      by_contra! no
      have hall : ∀ v ∈ edge f d 3 i, v.val + 1 < N := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        have ne := no j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        have lt := (f ((i*d+j) % (d*3))).isLt
        omega
      have bad := blue i hi
      change decide (∀ v ∈ edge f d 3 i, v.val + 1 < N) = false at bad
      exact (Bool.false_ne_true (bad.symm.trans (decide_eq_true hall)))
    obtain ⟨a, ha, ea⟩ := hit 0 (by decide)
    obtain ⟨b, hb, eb⟩ := hit 1 (by decide)
    obtain ⟨c, hc, ec⟩ := hit 2 (by decide)
    have same (x y : ℕ) (hx : (f (x % (d*3))).val + 1 = N)
        (hy : (f (y % (d*3))).val + 1 = N) : x % (d*3) = y % (d*3) :=
      inj (Nat.mod_lt _ (by omega : 0 < d*3)) (Nat.mod_lt _ (by omega : 0 < d*3))
        (Fin.ext (Nat.succ.inj (hx.trans hy.symm)))
    have e := same _ _ ea eb
    have e' := same _ _ ea ec
    rw [Nat.mod_eq_of_lt (by omega : 0*d+a < d*3), Nat.mod_eq_of_lt (by omega : 1*d+b < d*3)] at e
    rw [Nat.mod_eq_of_lt (by omega : 0*d+a < d*3)] at e'
    by_cases eq : c = d
    · rw [show 2*d+c = d*3 by omega, Nat.mod_self] at e'
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2*d+c < d*3)] at e'
      omega

-- The first two edges are traversed with their private vertices 1 and d+1
-- at opposite ends of the path. The third traverses the new link backwards.
private def triangle (d x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 0 else
  if x = d+1 then 2*d else if x = 2*d then d+1 else
  if x ≤ 2*d then x else if x+1 = 3*d then 3*d else 6*d-x

private def link (d j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = d then d+1 else if j = 1 then 3*d else 3*d+j

private def wrap (d x : ℕ) : ℕ := if x < d*4 then x else x-d*4

private lemma wrap_eq {d x : ℕ} (hx : x < 8*d) : x % (d*4) = wrap d x := by
  unfold wrap
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma triangle_lt {d x : ℕ} (hd : 2 ≤ d) (hx : x < d*3) : triangle d x < d*4 := by
  unfold triangle
  split_ifs <;> omega

private lemma triangle_inj {d : ℕ} (hd : 2 ≤ d) :
    Set.InjOn (triangle d) (Set.Iio (d*3)) := by
  intro x hx y hy eq
  change x < d*3 at hx
  change y < d*3 at hy
  unfold triangle at eq
  split_ifs at eq <;> omega

variable {d N : ℕ}

private lemma undo_swap (hd : 2 ≤ d) {x y : ℕ} (hx : x ≤ 2*d)
    (h : triangle d x = y) : triangle d y = x := by
  unfold triangle at h ⊢
  split_ifs at h ⊢ <;> omega

private lemma first (hd : 2 ≤ d) (f : ℕ → Fin N) :
    edge (fun x => f (triangle d x)) d 3 0 = (Finset.range (d+1)).image f := by
  ext z
  simp only [edge, Finset.mem_image, Finset.mem_range, Nat.zero_mul, Nat.zero_add]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [Nat.mod_eq_of_lt (by omega : j < d*3)]
    refine ⟨triangle d j, ?_, rfl⟩
    unfold triangle
    split_ifs <;> omega
  · rintro ⟨j,hj,rfl⟩
    refine ⟨triangle d j, ?_, ?_⟩
    · unfold triangle; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (show triangle d j < d*3 by unfold triangle; split_ifs <;> omega)]
      exact congrArg f (undo_swap hd (by omega) rfl)

private lemma second (hd : 2 ≤ d) (f : ℕ → Fin N) :
    edge (fun x => f (triangle d x)) d 3 1 =
      (Finset.range (d+1)).image (fun j => f (d+j)) := by
  ext z
  simp only [edge, Finset.mem_image, Finset.mem_range, Nat.one_mul]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [Nat.mod_eq_of_lt (by omega : d+j < d*3)]
    refine ⟨triangle d (d+j) - d, ?_, ?_⟩
    · unfold triangle; split_ifs <;> omega
    · congr 1; unfold triangle; split_ifs <;> omega
  · rintro ⟨j,hj,rfl⟩
    refine ⟨triangle d (d+j) - d, ?_, ?_⟩
    · unfold triangle; split_ifs <;> omega
    · have h : d + (triangle d (d+j) - d) < d*3 := by unfold triangle; split_ifs <;> omega
      rw [Nat.mod_eq_of_lt h]
      apply congrArg f
      apply undo_swap hd (by omega)
      unfold triangle
      split_ifs <;> omega

private lemma third (hd : 2 ≤ d) (f : ℕ → Fin N) :
    edge (fun x => f (triangle d x)) d 3 2 =
      (Finset.range (d+1)).image (fun j => f (link d (d-j))) := by
  apply Finset.image_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  change f (triangle d ((2*d+j) % (d*3))) = f (link d (d-j))
  by_cases h : j = d
  · rw [show 2*d+j = d*3 by omega, Nat.mod_self]
    simp [triangle, link, h]
  · rw [Nat.mod_eq_of_lt (by omega : 2*d+j < d*3)]
    congr 1
    unfold triangle link
    split_ifs <;> omega

-- Rotate the four blocks of unused vertices, leaving the distinguished
-- vertices as the corners of the new quadrangle.
private def redIndex (d x : ℕ) : ℕ :=
  if x = 0 ∨ x = d ∨ x = 2*d ∨ x = 3*d then x + 1
  else if x = 1 ∨ x = d+1 ∨ x = 2*d+1 ∨ x = 3*d+1 then wrap d (3*d+x-1)
  else wrap d (3*d+x)

private lemma red_lt (hd : 2 ≤ d) {x : ℕ} (hx : x < d*4) : redIndex d x < d*4 := by
  unfold redIndex wrap
  split_ifs <;> omega

private lemma red_inj (hd : 2 ≤ d) : Set.InjOn (redIndex d) (Set.Iio (d*4)) := by
  intro x hx y hy eq
  change x < d*4 at hx
  change y < d*4 at hy
  unfold redIndex wrap at eq
  split_ifs at eq <;> omega

private lemma red_link (hd : 2 ≤ d) {r j : ℕ}
    (hr : r = 0 ∨ r = d ∨ r = 2*d ∨ r = 3*d) (hj : j ≤ d) :
    redIndex d ((r+j) % (d*4)) = (r + link d j) % (d*4) := by
  have small : link d j < d*4 := by unfold link; split_ifs <;> omega
  rw [wrap_eq (by omega : r+j < 8*d), wrap_eq (by omega : r + link d j < 8*d)]
  unfold redIndex link wrap
  split_ifs <;> omega

private lemma reverse_link (d : ℕ) (f : ℕ → Fin N) :
    (Finset.range (d+1)).image (fun j => f (link d (d-j))) =
      (Finset.range (d+1)).image (fun j => f (link d j)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨d-j, by omega, rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨d-j, by omega, by rw [show d-(d-j) = j by omega]⟩

private lemma force_link (hd : 2 ≤ d) (col : Finset (Fin N) → Bool)
    (no : ¬ HasCycle N (d+1) 3 col false)
    (f : ℕ → Fin N) (hf : Set.InjOn f (Set.Iio (d*4)))
    (h₀ : col ((Finset.range (d+1)).image f) = false)
    (h₁ : col ((Finset.range (d+1)).image (fun j => f (d+j))) = false) :
    col ((Finset.range (d+1)).image (fun j => f (link d j))) = true := by
  by_contra! h
  apply no
  refine ⟨fun x => f (triangle d x), ?_, ?_⟩
  · intro x hx y hy eq
    exact triangle_inj hd hx hy (hf (triangle_lt hd hx) (triangle_lt hd hy) eq)
  · intro i hi
    change col (edge (fun x => f (triangle d x)) d 3 i) = false
    interval_cases i
    · rw [first hd]; exact h₀
    · rw [second hd]; exact h₁
    · rw [third hd, reverse_link]
      simpa using h

private lemma transfer (hd : 2 ≤ d) (col : Finset (Fin N) → Bool)
    (h : HasCycle N (d+1) 4 col false) (no : ¬ HasCycle N (d+1) 3 col false) :
    HasCycle N (d+1) 4 col true := by
  obtain ⟨f,hf,blue⟩ := h
  change Set.InjOn f (Set.Iio (d*4)) at hf
  change ∀ i < 4, col (edge f d 4 i) = false at blue
  refine ⟨fun x => f (redIndex d x), ?_, ?_⟩
  · intro x hx y hy eq
    exact red_inj hd hx hy (hf (red_lt hd hx) (red_lt hd hy) eq)
  · intro i hi
    let r := i*d
    have hr : r = 0 ∨ r = d ∨ r = 2*d ∨ r = 3*d := by
      dsimp [r]; interval_cases i <;> simp
    let g (x : ℕ) := f ((r+x) % (d*4))
    have hg : Set.InjOn g (Set.Iio (d*4)) := by
      intro x hx y hy eq
      change x < d*4 at hx
      change y < d*4 at hy
      have he : (r+x) % (d*4) = (r+y) % (d*4) :=
        hf (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) eq
      rw [wrap_eq (by omega : r+x < 8*d), wrap_eq (by omega : r+y < 8*d)] at he
      unfold wrap at he
      split_ifs at he <;> omega
    have next : col ((Finset.range (d+1)).image (fun j => g (d+j))) = false := by
      by_cases hi3 : i = 3
      · have e : (Finset.range (d+1)).image (fun j => g (d+j)) = edge f d 4 0 := by
          apply Finset.image_congr
          intro j _
          dsimp only [g, r]
          rw [hi3, show 3*d+(d+j) = j+d*4 by omega, Nat.add_mod_right, Nat.zero_mul,
            Nat.zero_add]
        rw [e]; exact blue 0 (by decide)
      · have e : (Finset.range (d+1)).image (fun j => g (d+j)) = edge f d 4 (i+1) := by
          apply Finset.image_congr
          intro j _
          dsimp only [g, r]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [e]; exact blue _ (by omega)
    have links := force_link hd col no g hg (blue i hi) next
    change col (edge (fun x => f (redIndex d x)) d 4 i) = true
    have e : edge (fun x => f (redIndex d x)) d 4 i =
        (Finset.range (d+1)).image (fun j => g (link d j)) := by
      apply Finset.image_congr
      intro j hj
      exact congrArg f (red_link hd hr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [e]
    exact links

end LooseTransfer

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R2.H2 := by
  rintro (_ | d) hk diag
  · omega
  refine ⟨?_, ?_⟩
  · intro col
    rcases diag col with red | blue
    · exact Or.inl red
    by_cases tri : HasCycle _ (d+1) 3 col false
    · exact Or.inr tri
    · exact Or.inl (LooseTransfer.transfer (by omega) col blue tri)
  · intro N h
    by_contra! small
    exact LooseTransfer.lower d N (by omega) (by omega) h
