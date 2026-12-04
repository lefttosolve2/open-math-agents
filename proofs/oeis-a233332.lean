import OMAStatements.S_oeis_a233332

open scoped BigOperators
open OMA.S_oeis_a233332

namespace Corona
abbrev C (n m : ℕ) := {c : Composition m // ∀ b ∈ c.blocks, b < n}

noncomputable def R (n m : ℕ) : ℤ := Nat.card (C n m)
def U (m : ℕ) : ℤ := 2 ^ (m - 1)

lemma small (n m : ℕ) (h : m < n) : R n m = U m := by
  have hp (c : Composition m) : ∀ b ∈ c.blocks, b < n := by
    intro b hb
    have := List.le_sum_of_mem hb
    rw [c.blocks_sum] at this
    omega
  let F : C n m ≃ Composition m := ⟨Subtype.val, fun c => ⟨c, hp c⟩, fun _ => rfl, fun _ => rfl⟩
  rw [R, Nat.card_congr F, Nat.card_eq_fintype_card, composition_card]
  simp [U]

def prepend (n m : ℕ) (p : Σ i : Fin (min m (n-1)), C n (m - min m (n-1) + i.val)) : C n m := by
  obtain ⟨i,c⟩ := p
  let z := m - min m (n-1) + i.val
  have hi := i.isLt
  have hm : min m (n-1) ≤ m := min_le_left ..
  have hn : min m (n-1) ≤ n-1 := min_le_right ..
  refine ⟨⟨(m-z) :: c.val.blocks, ?_, ?_⟩, ?_⟩
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · dsimp [z]; omega
    · exact c.val.blocks_pos hb
  · simp only [List.sum_cons, Composition.blocks_sum]
    dsimp [z]; omega
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · dsimp [z]; omega
    · exact c.property b hb

lemma prepend_bij (n m : ℕ) (hm : 0 < m) : Function.Bijective (prepend n m) := by
  have hmin : min m (n-1) ≤ m := min_le_left ..
  constructor
  · rintro ⟨i,c⟩ ⟨j,d⟩ h
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg (fun x : C n m => x.val.blocks) h
    change (m - (m - min m (n-1) + i.val)) :: c.val.blocks =
      (m - (m - min m (n-1) + j.val)) :: d.val.blocks at he
    rw [List.cons.injEq] at he
    have hij : i = j := Fin.ext (by omega)
    subst j
    congr 1
    exact Subtype.ext (Composition.ext he.2)
  · intro c
    have hsum := c.val.blocks_sum
    have hp := @c.val.blocks_pos
    have hlt := c.property
    cases h : c.val.blocks with
    | nil => simp [h] at hsum; omega
    | cons b bs =>
      simp only [h, List.sum_cons] at hsum
      have hb := hp (i := b) (by simp [h])
      have hbn := hlt b (by simp [h])
      have hbmin : b ≤ min m (n-1) := le_min (by omega) (by omega)
      let i : Fin (min m (n-1)) := ⟨min m (n-1)-b, by omega⟩
      have hz : bs.sum = m - min m (n-1) + i.val := by dsimp [i]; omega
      let d : C n (m - min m (n-1) + i.val) :=
        ⟨⟨bs, fun hj => hp (by simp only [h, List.mem_cons]; exact Or.inr hj), hz⟩,
          fun j hj => hlt j (by simp only [h, List.mem_cons]; exact Or.inr hj)⟩
      refine ⟨⟨i,d⟩, Subtype.ext (Composition.ext ?_)⟩
      change (m - (m - min m (n-1) + i.val)) :: bs = c.val.blocks
      rw [h, List.cons.injEq]
      exact ⟨by dsimp [i]; omega, rfl⟩

lemma recur (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : R n m = ∑ j ∈ Finset.Ico (m + 1 - n) m, R n j := by
  have hmin : m - min m (n-1) = m + 1 - n := by omega
  have hl : m - (m + 1 - n) = min m (n-1) := by omega
  have hc := Nat.card_eq_of_bijective (prepend n m) (prepend_bij n m hm)
  rw [Nat.card_sigma] at hc
  rw [Finset.sum_Ico_eq_sum_range, hl, ← Fin.sum_univ_eq_sum_range]
  simp only [R, ← hmin, ← Nat.cast_sum]
  exact_mod_cast hc.symm

noncomputable def D (n : ℕ) (m : ℕ) : ℤ := U m - R n m

lemma recur' (n m : ℕ) (hn : 2 ≤ n) (hm : n ≤ m + 1) :
    R n (m + 1) = 2 * R n m - R n (m + 1 - n) := by
  have h₀ := recur n m (by omega) (by omega)
  have h₁ := recur n (m+1) (by omega) (by omega)
  rw [Finset.sum_Ico_eq_sub _ (by omega)] at h₀ h₁
  rw [show m + 1 + 1 - n = (m + 1 - n) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ] at h₁
  linarith

lemma u_succ (m : ℕ) (hm : 0 < m) : U (m+1) = 2 * U m := by
  unfold U
  rw [show m + 1 - 1 = (m-1)+1 by omega, pow_succ]
  ring

lemma diff_base (n : ℕ) (hn : 2 ≤ n) : D n n = 1 := by
  have h := recur' n (n-1) hn (by omega)
  rw [show n-1+1=n by omega, Nat.sub_self, small n (n-1) (by omega), small n 0 (by omega)] at h
  have hu := u_succ (n-1) (by omega)
  rw [show n-1+1=n by omega] at hu
  have hz : U 0 = 1 := by rfl
  unfold D
  linarith

lemma diff_dvd (n r : ℕ) (hn : 2 ≤ n) (hr : r < n) : (2 : ℤ) ^ (r-1) ∣ D n (n+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases h : r = 0
    · subst r; simp
    have hd := recur' n (n+r) hn (by omega)
    rw [show n+r+1-n=r+1 by omega, small n (r+1) hr] at hd
    have he : D n (n+(r+1)) = 2 * D n (n+r) + U (r+1) := by
      rw [D, D, ← Nat.add_assoc, u_succ (n+r) (by omega), hd]
      ring
    obtain ⟨z,hz⟩ := ih (by omega)
    rw [he, hz, U, Nat.add_sub_cancel]
    refine dvd_add ⟨z, ?_⟩ (dvd_refl _)
    calc
      2 * ((2 : ℤ) ^ (r-1) * z) = 2 ^ ((r-1)+1) * z := by rw [pow_succ]; ring
      _ = 2 ^ r * z := by rw [show r-1+1=r by omega]

abbrev E (n : ℕ) := Fin 4 → Fin (n-1)
abbrev G {n : ℕ} (k : ℕ) (e : E n) (i : Fin 4) := cornerGap n k e i

lemma g0 {n k : ℕ} (e : E n) : G k e 0 = (n : ℤ) - k + (e 3).val - (e 0).val := rfl
lemma g1 {n k : ℕ} (hk : k ≤ n) (e : E n) : G k e 1 = (k : ℤ) + (e 0).val - (e 1).val := by
  change (n : ℤ) - ((n-k : ℕ) : ℤ) + (e 0).val - (e 1).val = _
  rw [Nat.cast_sub hk]; ring
lemma g2 {n k : ℕ} (e : E n) : G k e 2 = (n : ℤ) - k + (e 1).val - (e 2).val := rfl
lemma g3 {n k : ℕ} (hk : k ≤ n) (e : E n) : G k e 3 = (k : ℤ) + (e 2).val - (e 3).val := by
  change (n : ℤ) - ((n-k : ℕ) : ℤ) + (e 2).val - (e 3).val = _
  rw [Nat.cast_sub hk]; ring

lemma gsum {n k : ℕ} (hk : k ≤ n) (e : E n) : G k e 0 + G k e 1 + G k e 2 + G k e 3 = 2 * (n : ℤ) := by
  simp only [g0, g1 hk, g2, g3 hk]; ring

lemma g_lt {n k : ℕ} (hk : k ≤ n) (e : E n) (i : Fin 4) : G k e i < 2 * (n : ℤ) := by
  have h0 := (e 0).isLt
  have h1 := (e 1).isLt
  have h2 := (e 2).isLt
  have h3 := (e 3).isLt
  fin_cases i
  · change G k e 0 < _; rw [g0]; omega
  · change G k e 1 < _; rw [g1 hk]; omega
  · change G k e 2 < _; rw [g2]; omega
  · change G k e 3 < _; rw [g3 hk]; omega

lemma adjacent {n k : ℕ} (hk : k ≤ n) (e : E n) :
    (G k e 0 < n ∨ G k e 1 < n) ∧ (G k e 1 < n ∨ G k e 2 < n) ∧
    (G k e 2 < n ∨ G k e 3 < n) ∧ (G k e 3 < n ∨ G k e 0 < n) := by
  have h0 := (e 0).isLt
  have h1 := (e 1).isLt
  have h2 := (e 2).isLt
  have h3 := (e 3).isLt
  simp only [g0, g1 hk, g2, g3 hk]
  exact ⟨by omega, by omega, by omega, by omega⟩

def rot {n : ℕ} : E n ≃ E n where
  toFun e i := e (i+2)
  invFun e i := e (i+2)
  left_inv e := by funext i; fin_cases i <;> rfl
  right_inv e := by funext i; fin_cases i <;> rfl

def W (g : ℤ) : ℤ := if g < 0 then 0 else 2 ^ (g.toNat-1)
noncomputable def B (n : ℕ) (g : ℤ) : ℤ := if g < 0 then 0 else D n g.toNat

lemma gap_formula (n : ℕ) (g : ℤ) : (gapCount n g : ℤ) = W g - B n g := by
  by_cases h : g < 0 <;> simp [gapCount, W, B, D, U, R, h]

lemma b_small (n : ℕ) (g : ℤ) (h : g < n) : B n g = 0 := by
  by_cases hg : g < 0
  · simp [B, hg]
  · simp [B, hg, D, small n g.toNat (by omega : g.toNat < n)]

lemma b_base (n : ℕ) (hn : 2 ≤ n) : B n (n : ℤ) = 1 := by
  simp [B, diff_base n hn]

lemma b_dvd (n : ℕ) (g : ℤ) (hn : 2 ≤ n) (ha : (n : ℤ) ≤ g) (hb : g < 2*(n : ℤ)) :
    (2 : ℤ) ^ (g.toNat-n-1) ∣ B n g := by
  have hg : ¬g < 0 := by omega
  simpa only [B, if_neg hg, show n+(g.toNat-n)=g.toNat by omega] using diff_dvd n (g.toNat-n) hn (by omega)

lemma u4 (n : ℕ) (a b c d : ℤ) (hs : a+b+c+d = 2*(n : ℤ)) :
    (2 : ℤ)^(n-3) ∣ W a*W b*W c*W d := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> by_cases hc : c < 0 <;> by_cases hd : d < 0 <;>
    simp [W, ha, hb, hc, hd, ← pow_add]
  exact pow_dvd_pow _ (by omega)

lemma single (n : ℕ) (hn : 3 ≤ n) (a b c d : ℤ) (hs : a+b+c+d = 2*(n : ℤ)) (ha' : a < 2*(n : ℤ)) :
    (2 : ℤ)^(n-3) ∣ 2 * (B n a * W b * W c * W d) := by
  by_cases ha : a < n
  · simp [b_small n a ha]
  by_cases hb : b < 0 <;> by_cases hc : c < 0 <;> by_cases hd : d < 0 <;>
    simp [W, hb, hc, hd]
  obtain ⟨z,hz⟩ := b_dvd n a (by omega) (by omega) ha'
  let p := a.toNat-n-1
  let q := b.toNat-1
  let r := c.toNat-1
  let s := d.toNat-1
  have he : 2 * ((2 : ℤ)^p*z*2^q*2^r*2^s) = (2 : ℤ)^(1+p+q+r+s) * z := by
    simp only [pow_add, pow_one]
    ring
  rw [hz, he]
  apply dvd_mul_of_dvd_left
  exact pow_dvd_pow _ (by dsimp [p,q,r,s]; omega)

lemma double (n : ℕ) (hn : 3 ≤ n) (a b c d : ℤ) (hs : a+b+c+d = 2*(n : ℤ)) :
    B n a * B n b * W c * W d = if a=n ∧ b=n ∧ c=0 ∧ d=0 then 1 else 0 := by
  by_cases ha : a < n
  · have h : a ≠ (n : ℤ) := by omega
    simp [b_small n a ha, h]
  by_cases hb : b < n
  · have h : b ≠ (n : ℤ) := by omega
    simp [b_small n b hb, h]
  by_cases hc : c < 0
  · have h : c ≠ 0 := by omega
    simp [W, hc, h]
  by_cases hd : d < 0
  · have h : d ≠ 0 := by omega
    simp [W, hd, h]
  have h1 : a = (n : ℤ) := by omega
  have h2 : b = (n : ℤ) := by omega
  have h3 : c = 0 := by omega
  have h4 : d = 0 := by omega
  simp [h1, h2, h3, h4, b_base n (by omega : 2 ≤ n), W]

abbrev Pattern (n t : ℕ) (e : E n) : Prop :=
  (e 0).val + t = (e 1).val ∧ e 0 = e 2 ∧ e 1 = e 3

def alternating (n t : ℕ) (a : Fin (n-1-t)) : {e : E n // Pattern n t e} := by
  have ha := a.isLt
  let lo : Fin (n-1) := ⟨a.val, by omega⟩
  let hi : Fin (n-1) := ⟨a.val + t, by omega⟩
  exact ⟨fun i => if i.val % 2 = 0 then lo else hi, ⟨rfl, rfl, rfl⟩⟩

lemma alternating_bij (n t : ℕ) : Function.Bijective (alternating n t) := by
  constructor
  · intro a b h
    apply Fin.ext
    exact congrArg (fun x : {e : E n // Pattern n t e} => (x.val 0).val) h
  · rintro ⟨e, h⟩
    have he := (e 1).isLt
    obtain ⟨ht, h02, h13⟩ := h
    refine ⟨⟨(e 0).val, by omega⟩, Subtype.ext ?_⟩
    funext i
    fin_cases i
    · exact Fin.ext rfl
    · exact Fin.ext ht
    · exact h02
    · exact (Fin.ext ht).trans h13

def turn {n : ℕ} : E n ≃ E n where
  toFun e i := e (i + 1)
  invFun e i := e (i + 3)
  left_inv e := by funext i; fin_cases i <;> rfl
  right_inv e := by funext i; fin_cases i <;> rfl

lemma sumPattern (n t : ℕ) : (∑ e : E n, if Pattern n t e then (1 : ℤ) else 0) = (n-1-t : ℕ) := by
  have hc := Nat.card_eq_of_bijective (alternating n t) (alternating_bij n t)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Fintype.card_subtype (Pattern n t)).symm.trans hc.symm

noncomputable def P {n : ℕ} (k : ℕ) (e : E n) (i j l m : Fin 4) : ℤ :=
  if G k e i=n ∧ G k e j=n ∧ G k e l=0 ∧ G k e m=0 then 1 else 0

lemma count0 (n k : ℕ) (hk : k ≤ n) :
    (∑ e : E n, P k e 0 2 1 3) = (n-1-k : ℕ) := by
  rw [← sumPattern n k]
  apply Finset.sum_congr rfl
  intro e _
  unfold P
  congr 1
  apply propext
  simp only [g0, g1 hk, g2, g3 hk, Pattern, Fin.ext_iff]
  constructor
  · intro h; exact ⟨by omega, by omega, by omega⟩
  · intro h; exact ⟨by omega, by omega, by omega, by omega⟩

lemma count1 (n k : ℕ) (hk : k ≤ n) :
    (∑ e : E n, P k e 1 3 0 2) = (n-1-(n-k) : ℕ) := by
  rw [← sumPattern n (n-k)]
  rw [← (turn (n := n)).sum_comp (fun e => if Pattern n (n-k) e then (1 : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro e _
  unfold P
  congr 1
  apply propext
  simp only [g0, g1 hk, g2, g3 hk, Pattern, Fin.ext_iff]
  change _ ↔ (e 1).val + (n-k) = (e 2).val ∧ (e 1).val = (e 3).val ∧ (e 2).val = (e 0).val
  constructor
  · intro h; exact ⟨by omega, by omega, by omega⟩
  · intro h; exact ⟨by omega, by omega, by omega, by omega⟩

noncomputable def Q {n : ℕ} (k : ℕ) (e : E n) (i : Fin 4) : ℤ :=
  B n (G k e i) * W (G k e (i+1)) * W (G k e (i+2)) * W (G k e (i+3))

def V {n : ℕ} (k : ℕ) (e : E n) : ℤ := W (G k e 0) * W (G k e 1) * W (G k e 2) * W (G k e 3)

lemma expand (u v : Fin 4 → ℤ) (h01 : v 0*v 1=0) (h12 : v 1*v 2=0)
    (h23 : v 2*v 3=0) (h30 : v 3*v 0=0) :
    (u 0-v 0)*(u 1-v 1)*(u 2-v 2)*(u 3-v 3) =
    u 0*u 1*u 2*u 3 - (v 0*u 1*u 2*u 3 + v 1*u 2*u 3*u 0 + v 2*u 3*u 0*u 1 + v 3*u 0*u 1*u 2)
      + v 0*v 2*u 1*u 3 + v 1*v 3*u 0*u 2 := by
  linear_combination (u 2*u 3-v 2*u 3-u 2*v 3+v 2*v 3)*h01 + (u 0*u 3-u 0*v 3)*h12 +
    (u 0*u 1-v 0*u 1)*h23 + (u 1*u 2)*h30

lemma term {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) (e : E n) :
    (↑(∏ i : Fin 4, gapCount n (G k e i)) : ℤ) =
    V k e - (Q k e 0 + Q k e 1 + Q k e 2 + Q k e 3) + P k e 0 2 1 3 + P k e 1 3 0 2 := by
  have h : ∀ i j : Fin 4, (G k e i < n ∨ G k e j < n) → B n (G k e i) * B n (G k e j) = 0 := by
    intro i j h
    rcases h with h | h <;> simp [b_small n _ h]
  obtain ⟨h01,h12,h23,h30⟩ := adjacent hk e
  have ex := expand (fun i => W (G k e i)) (fun i => B n (G k e i))
    (h 0 1 h01) (h 1 2 h12) (h 2 3 h23) (h 3 0 h30)
  have hs := gsum hk e
  have d0 := double n hn (G k e 0) (G k e 2) (G k e 1) (G k e 3) (by linarith)
  have d1 := double n hn (G k e 1) (G k e 3) (G k e 0) (G k e 2) (by linarith)
  rw [Nat.cast_prod, Fin.prod_univ_four]
  simp only [gap_formula]
  rw [ex, d0, d1]
  rfl

lemma rotQ {n k : ℕ} (e : E n) (i : Fin 4) : Q k (rot e) i = Q k e (i+2) := by
  fin_cases i <;> rfl

lemma singles {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    (2 : ℤ)^(n-3) ∣ ∑ e : E n, (Q k e 0 + Q k e 1 + Q k e 2 + Q k e 3) := by
  have h0 : (∑ e : E n, Q k e 2) = ∑ e : E n, Q k e 0 := by
    simpa only [Function.comp_apply, rotQ, show (0 : Fin 4)+2=2 from rfl] using
      (rot (n := n)).sum_comp (fun e => Q k e 0)
  have h1 : (∑ e : E n, Q k e 3) = ∑ e : E n, Q k e 1 := by
    simpa only [Function.comp_apply, rotQ, show (1 : Fin 4)+2=3 from rfl] using
      (rot (n := n)).sum_comp (fun e => Q k e 1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h0, h1]
  rw [show (∑ e : E n, Q k e 0) + (∑ e : E n, Q k e 1) + (∑ e : E n, Q k e 0) + (∑ e : E n, Q k e 1) =
      2 * (∑ e : E n, Q k e 0) + 2 * (∑ e : E n, Q k e 1) by ring]
  simp only [Finset.mul_sum]
  apply dvd_add <;> apply Finset.dvd_sum <;> intro e _
  · exact single n hn (G k e 0) (G k e 1) (G k e 2) (G k e 3) (gsum hk e) (g_lt hk e 0)
  · have hs := gsum hk e
    exact single n hn (G k e 1) (G k e 2) (G k e 3) (G k e 0) (by linarith) (g_lt hk e 1)

lemma finish (n a : ℕ) (hn : 3 ≤ n) (v s x y : ℤ)
    (h : (a : ℤ) = v-s+x+y) (hc : x+y=(n : ℤ)-2)
    (hv : (2 : ℤ)^(n-3) ∣ v) (hs : (2 : ℤ)^(n-3) ∣ s) : Nat.ModEq (2^(n-3)) a (n-2) := by
  apply Nat.modEq_iff_dvd.mpr
  push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
  rw [h, show (n : ℤ) - 2 - (v - s + x + y) = s-v by linarith]
  exact dvd_sub hs hv
end Corona

open Corona in
theorem OMA.solution : type_of% @OMA.S_oeis_a233332.main := by
  intro n k hn hk hk'
  have hkn : k ≤ n := by omega
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (E n))) rfl (fun e _ => term hn hkn e)
  rw [← Nat.cast_sum] at h
  change (A n k : ℤ) = _ at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, count0 n k hkn, count1 n k hkn] at h
  have hc : ((n-1-k : ℕ) : ℤ) + ((n-1-(n-k) : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hv : (2 : ℤ)^(n-3) ∣ ∑ e : E n, V k e := by
    apply Finset.dvd_sum
    intro e _
    exact u4 n _ _ _ _ (gsum hkn e)
  exact finish n (A n k) hn _ _ _ _ h hc hv (singles hn hkn)
