import OMAStatements.S_arxiv_2607_20765
-- Credit: @Oceanswave

/-!
If a unit `u` of `ZMod 333` fixes both sequences of a length-333 Legendre pair `(a, b)`,
then `u ≡ 1 (mod 3)`: otherwise `u ≡ 2 (mod 3)` forces the compressed mod-3 sums to satisfy
`c₁ = c₂`, `d₁ = d₂`, leading to `(3 c₁ - A)² + (3 d₁ - B)² = 668` with both terms even,
so `x² + y² = 167`, impossible modulo 4.
-/

open OMA.S_arxiv_2607_20765 (reduce autocorrelation)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20765.main := by
  intro a b u hab hauto hfix
  by_contra hne1
  have hu1 : reduce (u : ZMod 333) * reduce ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hu2 : reduce (u : ZMod 333) = 2 := by
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hz3 (reduce (u : ZMod 333)) with h0 | h1 | h2
    · rw [h0, zero_mul] at hu1
      exact absurd hu1 zero_ne_one
    · exact absurd h1 hne1
    · exact h2
  have hu2_inv : reduce ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) = 2 := by
    rw [hu2] at hu1
    exact (by decide : ∀ y : ZMod 3, (2 : ZMod 3) * y = 1 → y = 2) _ hu1
  let S : ZMod 3 → Finset (ZMod 333) := fun r => Finset.univ.filter fun j => reduce j = r
  let c : (ZMod 333 → ℤ) → ZMod 3 → ℤ := fun f r => ∑ j ∈ S r, f j
  have hsum3 : ∀ g : ZMod 3 → ℤ, ∑ r : ZMod 3, g r = g 0 + g 1 + g 2 := fun g => by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ← add_assoc]
  have hcard : ∀ r : ZMod 3, (S r).card = 111 := by
    intro r
    have h := Finset.card_nbij' (s := S r) (t := (Finset.univ : Finset (Fin 111)))
      (fun x => (⟨x.val / 3, by have := x.val_lt; omega⟩ : Fin 111))
      (fun k => ((3 * k.val + r.val : ℕ) : ZMod 333))
      (fun _ _ => Finset.mem_univ _)
      (fun k _ => by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_natCast, Nat.cast_add, Nat.cast_mul,
          show ((3 : ℕ) : ZMod 3) = 0 from by decide, zero_mul, zero_add, ZMod.natCast_zmod_val])
      (fun x hx => by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hrx : reduce x = (x.val : ZMod 3) := by
          rw [← map_natCast reduce x.val, ZMod.natCast_zmod_val]
        have hrval : r.val = x.val % 3 := by rw [← hx, hrx, ZMod.val_natCast]
        have hsum : 3 * (x.val / 3) + r.val = x.val := by omega
        dsimp only
        rw [hsum, ZMod.natCast_zmod_val])
      (fun k _ => by
        apply Fin.ext
        have hlt : 3 * k.val + r.val < 333 := by have := k.isLt; have := r.val_lt; omega
        dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have := r.val_lt; omega)
    rw [h, Finset.card_univ, Fintype.card_fin]
  have sum_auto : ∀ f : ZMod 333 → ℤ,
      (∑ j : ZMod 333, f j) ^ 2 = ∑ s : ZMod 333, autocorrelation f s := by
    intro f
    rw [sq, Finset.sum_mul_sum]
    have hre : ∀ j : ZMod 333,
        ∑ k : ZMod 333, f j * f k = ∑ s : ZMod 333, f j * f (j + s) := by
      intro j
      refine Finset.sum_nbij' (fun k => k - j) (fun s => j + s)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => by abel) (fun _ _ => by abel)
        (fun k _ => by rw [show j + (k - j) = k by abel])
    simp_rw [hre]
    exact Finset.sum_comm
  let A : ℤ := ∑ j : ZMod 333, a j
  let B : ℤ := ∑ j : ZMod 333, b j
  have hAB2 : A ^ 2 + B ^ 2 = 2 := by
    change (∑ j : ZMod 333, a j) ^ 2 + (∑ j : ZMod 333, b j) ^ 2 = 2
    rw [sum_auto a, sum_auto b, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 333))]
    have h0 : autocorrelation a 0 + autocorrelation b 0 = 666 := by
      unfold autocorrelation
      have ha1 : ∀ j : ZMod 333, a j * a (j + 0) = 1 := fun j => by
        rw [add_zero]; rcases (hab j).1 with h | h <;> rw [h] <;> norm_num
      have hb1 : ∀ j : ZMod 333, b j * b (j + 0) = 1 := fun j => by
        rw [add_zero]; rcases (hab j).2 with h | h <;> rw [h] <;> norm_num
      simp_rw [ha1, hb1]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
      norm_num
    have hne : ∑ s ∈ (Finset.univ : Finset (ZMod 333)).erase 0,
        (autocorrelation a s + autocorrelation b s) = -664 := by
      rw [Finset.sum_congr rfl (fun s hs => hauto s (Finset.ne_of_mem_erase hs)),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      norm_num
    rw [h0, hne]
    norm_num
  have hsq1 : ∀ x y : ℤ, x ^ 2 + y ^ 2 = 2 → x ^ 2 = 1 := by
    intro x y hxy
    have hx1 : x ≤ 1 := by by_contra h; nlinarith [show (2 : ℤ) ≤ x by omega]
    have hx2 : -1 ≤ x := by by_contra h; nlinarith [show x ≤ -2 by omega]
    have hy1 : y ≤ 1 := by by_contra h; nlinarith [show (2 : ℤ) ≤ y by omega]
    have hy2 : -1 ≤ y := by by_contra h; nlinarith [show y ≤ -2 by omega]
    have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega
  have hA2 : A ^ 2 = 1 := hsq1 A B hAB2
  have hB2 : B ^ 2 = 1 := hsq1 B A (by linarith)
  have hAsum : A = c a 0 + c a 1 + c a 2 := by
    change ∑ j : ZMod 333, a j = c a 0 + c a 1 + c a 2
    rw [← Finset.sum_fiberwise Finset.univ reduce a, hsum3]
  have hBsum : B = c b 0 + c b 1 + c b 2 := by
    change ∑ j : ZMod 333, b j = c b 0 + c b 1 + c b 2
    rw [← Finset.sum_fiberwise Finset.univ reduce b, hsum3]
  have sym_c : ∀ f : ZMod 333 → ℤ, (∀ j, f ((u : ZMod 333) * j) = f j) → c f 1 = c f 2 := by
    intro f hf
    refine Finset.sum_nbij' (fun j => (u : ZMod 333) * j)
      (fun j => ((u⁻¹ : (ZMod 333)ˣ) : ZMod 333) * j)
      (fun j hj => ?_) (fun j hj => ?_)
      (fun _ _ => by rw [← mul_assoc, Units.inv_mul, one_mul])
      (fun _ _ => by rw [← mul_assoc, Units.mul_inv, one_mul])
      (fun j _ => (hf j).symm)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [map_mul, hu2, hj, mul_one]
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [map_mul, hu2_inv, hj]
      decide
  have hca : c a 1 = c a 2 := sym_c a (fun j => (hfix j).1)
  have hcb : c b 1 = c b 2 := sym_c b (fun j => (hfix j).2)
  have hcomp : ∀ f : ZMod 333 → ℤ,
      ∑ s ∈ S 1, autocorrelation f s = c f 0 * c f 1 + c f 1 * c f 2 + c f 2 * c f 0 := by
    intro f
    unfold autocorrelation
    rw [Finset.sum_comm]
    have hshift : ∀ j : ZMod 333,
        ∑ s ∈ S 1, f j * f (j + s) = f j * c f (reduce j + 1) := by
      intro j
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij' (fun s => j + s) (fun k => k - j)
        (fun s hs => ?_) (fun k hk => ?_)
        (fun _ _ => by abel) (fun _ _ => by abel) (fun _ _ => rfl)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [map_add, hs]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [map_sub, hk]; abel
    simp_rw [hshift]
    rw [← Finset.sum_fiberwise Finset.univ reduce (fun j => f j * c f (reduce j + 1)), hsum3]
    have hfib : ∀ r : ZMod 3,
        ∑ j ∈ S r, f j * c f (reduce j + 1) = c f r * c f (r + 1) := by
      intro r
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        ← Finset.sum_mul]
    rw [hfib 0, hfib 1, hfib 2,
      show (0 : ZMod 3) + 1 = 1 from by decide,
      show (1 : ZMod 3) + 1 = 2 from by decide,
      show (2 : ZMod 3) + 1 = 0 from by decide]
  have h222 : (c a 0 * c a 1 + c a 1 * c a 2 + c a 2 * c a 0) +
      (c b 0 * c b 1 + c b 1 * c b 2 + c b 2 * c b 0) = -222 := by
    rw [← hcomp a, ← hcomp b, ← Finset.sum_add_distrib]
    have hne0 : ∀ s ∈ S 1, s ≠ 0 := by
      intro s hs h0
      have h1 : reduce s = 1 := (Finset.mem_filter.mp hs).2
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    rw [Finset.sum_congr rfl (fun s hs => hauto s (hne0 s hs)),
      Finset.sum_const, nsmul_eq_mul, hcard 1]
    norm_num
  have h668 : (3 * c a 1 - A) ^ 2 + (3 * c b 1 - B) ^ 2 = 668 := by
    rw [← hca] at hAsum h222
    rw [← hcb] at hBsum h222
    linear_combination hA2 + hB2 - 3 * h222 - 6 * c a 1 * hAsum - 6 * c b 1 * hBsum
  have hpar : ∀ f : ZMod 333 → ℤ, (∀ j, f j = 1 ∨ f j = -1) → c f 1 % 2 = 1 := by
    intro f hf
    have hdvd : (2 : ℤ) ∣ c f 1 - 111 := by
      have hsub : c f 1 - 111 = ∑ j ∈ S 1, (f j - 1) := by
        change (∑ j ∈ S 1, f j) - 111 = ∑ j ∈ S 1, (f j - 1)
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard 1]
        push_cast
        ring
      rw [hsub]
      exact Finset.dvd_sum fun j _ => by
        rcases hf j with h | h
        · rw [h]; exact ⟨0, by norm_num⟩
        · rw [h]; exact ⟨-1, by norm_num⟩
    rcases hdvd with ⟨k, hk⟩
    omega
  have hca_odd : c a 1 % 2 = 1 := hpar a (fun j => (hab j).1)
  have hcb_odd : c b 1 % 2 = 1 := hpar b (fun j => (hab j).2)
  have hA_odd : A % 2 = 1 := by
    have hmul : (A - 1) * (A + 1) = 0 := by linear_combination hA2
    rcases mul_eq_zero.mp hmul with h | h <;> omega
  have hB_odd : B % 2 = 1 := by
    have hmul : (B - 1) * (B + 1) = 0 := by linear_combination hB2
    rcases mul_eq_zero.mp hmul with h | h <;> omega
  let x : ℤ := (3 * c a 1 - A) / 2
  let y : ℤ := (3 * c b 1 - B) / 2
  have hx : 3 * c a 1 - A = 2 * x := by omega
  have hy : 3 * c b 1 - B = 2 * y := by omega
  have h167 : x ^ 2 + y ^ 2 = 167 := by
    rw [hx, hy] at h668
    have h4 : 4 * (x ^ 2 + y ^ 2) = 4 * 167 := by linear_combination h668
    omega
  let qx : ℤ := x / 2
  let rx : ℤ := x % 2
  let qy : ℤ := y / 2
  let ry : ℤ := y % 2
  have hxq : x = 2 * qx + rx := by omega
  have hyq : y = 2 * qy + ry := by omega
  have hxr : rx = 0 ∨ rx = 1 := by omega
  have hyr : ry = 0 ∨ ry = 1 := by omega
  rw [hxq, hyq] at h167
  rcases hxr with h1 | h1 <;> rcases hyr with h2 | h2 <;>
    rw [h1, h2] at h167 <;> ring_nf at h167 <;> omega
