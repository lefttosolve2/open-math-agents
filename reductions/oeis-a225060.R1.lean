import OMAStatements.S_oeis_a225060

/-!
The discriminant equation determines the third coefficient from the
first two. Reduction bounds the first coefficient by `sqrt (n / 3)`.
This gives a kernel-checkable finite count and eliminates every
non-seven residue through 1024 except the first record, 3.
-/

namespace OMA.R_oeis_a225060_R1

open OMA.S_oeis_a225060

private def Valid (n : ℕ) (a b c : ℤ) : Prop :=
  b ^ 2 - 4 * a * c = -(n : ℤ) ∧ |b| ≤ a ∧ a ≤ c ∧
    ((|b| = a ∨ a = c) → 0 ≤ b) ∧ Int.gcd (Int.gcd a b) c = 1

private instance (n : ℕ) (a b c : ℤ) : Decidable (Valid n a b c) := by
  unfold Valid
  infer_instance

private noncomputable def forms (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (1 : ℤ) n).filter
    (fun t => Valid n t.1 t.2.1 t.2.2)

private def bound (n : ℕ) : ℤ := Nat.sqrt (n / 3)

private def third (n : ℕ) (a b : ℤ) : ℤ := ((n : ℤ) + b ^ 2) / (4 * a)

private noncomputable def pairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) (bound n) ×ˢ Finset.Icc (-bound n) (bound n)).filter
    (fun t => Valid n t.1 t.2 (third n t.1 t.2))

private noncomputable def count (n : ℕ) : ℕ := (pairs n).card

private theorem coefficient_bounds {n : ℕ} {a b c : ℤ} (ha : 1 ≤ a)
    (hv : Valid n a b c) : a ≤ bound n ∧ c ≤ (n : ℤ) ∧ c = third n a b := by
  obtain ⟨he, hab, hac, _, _⟩ := hv
  have hb := abs_le.mp hab
  have hbb : b ^ 2 ≤ a ^ 2 := by
    have ht := mul_nonneg (by omega : 0 ≤ a - b) (by omega : 0 ≤ a + b)
    nlinarith only [ht]
  have haa : a ^ 2 ≤ a * c := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hac (by omega : 0 ≤ a)
  have hcc : c ≤ a * c := by
    simpa using mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ c)
  have hroot : a ≤ bound n := by
    have hcast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have ha' : a.toNat ≤ Nat.sqrt (n / 3) := by
      apply Nat.le_sqrt'.2
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
      have hpoly : (a.toNat : ℤ) ^ 2 * 3 ≤ (n : ℤ) := by
        rw [hcast]
        nlinarith only [he, hbb, haa]
      exact_mod_cast hpoly
    have hc' : (a.toNat : ℤ) ≤ (Nat.sqrt (n / 3) : ℤ) := by exact_mod_cast ha'
    simpa only [hcast, bound] using hc'
  refine ⟨hroot, by nlinarith only [he, hbb, haa, hcc], ?_⟩
  unfold third
  rw [show (n : ℤ) + b ^ 2 = (4 * a) * c by nlinarith only [he]]
  symm
  exact Int.mul_ediv_cancel_left c (show (4 * a : ℤ) ≠ 0 by omega)

/-- The bounded two-coefficient count agrees with the original triple count. -/
theorem count_eq (n : ℕ) : count n = h n := by
  change (pairs n).card = (forms n).card
  apply Finset.card_bij' (fun p _ => (p.1, p.2, third n p.1 p.2))
    (fun t _ => (t.1, t.2.1))
  · rintro ⟨a, b⟩ hm
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
    obtain ⟨⟨⟨ha, _⟩, _⟩, hv⟩ := hm
    have hc := (coefficient_bounds ha hv).2.1
    have hle := hv.2.2.1
    have hb := abs_le.mp hv.2.1
    simp only [forms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨ha, by omega⟩, ⟨⟨by omega, by omega⟩, by omega, hc⟩⟩, hv⟩
  · rintro ⟨a, b, c⟩ hm
    simp only [forms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
    obtain ⟨⟨⟨ha, _⟩, _⟩, hv⟩ := hm
    obtain ⟨ha', _, hc⟩ := coefficient_bounds ha hv
    have hb := abs_le.mp hv.2.1
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨ha, ha'⟩, by omega, by omega⟩, hc ▸ hv⟩
  · intro p _
    rfl
  · rintro ⟨a, b, c⟩ hm
    simp only [forms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
    obtain ⟨⟨⟨ha, _⟩, _⟩, hv⟩ := hm
    rw [(coefficient_bounds ha hv).2.2]

private instance (n : ℕ) : Decidable (IsDisc n) := by
  unfold IsDisc
  infer_instance

private noncomputable def verify (m n : ℕ) : Bool :=
  if n = 3 ∨ n % 8 = 7 ∨ ¬IsDisc n then true
  else decide (IsDisc m ∧ m < n ∧ count n ≤ count m)

private theorem verify_sound {m n : ℕ} (hcheck : verify m n = true)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 := by
  by_contra h7
  have hp : ¬(n = 3 ∨ n % 8 = 7 ∨ ¬IsDisc n) := by
    simpa [h3, h7] using hn.1
  rw [verify, if_neg hp] at hcheck
  obtain ⟨hd, hlt, hle⟩ : IsDisc m ∧ m < n ∧ count n ≤ count m := of_decide_eq_true hcheck
  rw [count_eq, count_eq] at hle
  exact (not_lt_of_ge hle) (hn.2 m hd hlt)

private theorem block_sound {m lo len n : ℕ}
    (hc : (List.range len).all (fun i => verify m (lo + i)) = true)
    (hlo : lo ≤ n) (hhi : n < lo + len) (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 := by
  have hm : n - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp hc _ hm
  rw [show lo + (n - lo) = n by omega] at ht
  exact verify_sound ht hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block0 {n : ℕ} (hlo : 4 ≤ n) (hhi : n < 16)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 3) (lo := 4) (len := 12) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block1 {n : ℕ} (hlo : 16 ≤ n) (hhi : n < 24)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 15) (lo := 16) (len := 8) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block2 {n : ℕ} (hlo : 24 ≤ n) (hhi : n < 40)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 23) (lo := 24) (len := 16) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block3 {n : ℕ} (hlo : 40 ≤ n) (hhi : n < 48)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 39) (lo := 40) (len := 8) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block4 {n : ℕ} (hlo : 48 ≤ n) (hhi : n < 72)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 47) (lo := 48) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block5 {n : ℕ} (hlo : 72 ≤ n) (hhi : n < 96)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 71) (lo := 72) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block6 {n : ℕ} (hlo : 96 ≤ n) (hhi : n < 120)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 95) (lo := 96) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block7 {n : ℕ} (hlo : 120 ≤ n) (hhi : n < 144)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 119) (lo := 120) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block8 {n : ℕ} (hlo : 144 ≤ n) (hhi : n < 168)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 119) (lo := 144) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block9 {n : ℕ} (hlo : 168 ≤ n) (hhi : n < 192)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 167) (lo := 168) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block10 {n : ℕ} (hlo : 192 ≤ n) (hhi : n < 216)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 191) (lo := 192) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block11 {n : ℕ} (hlo : 216 ≤ n) (hhi : n < 240)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 215) (lo := 216) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block12 {n : ℕ} (hlo : 240 ≤ n) (hhi : n < 264)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 239) (lo := 240) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block13 {n : ℕ} (hlo : 264 ≤ n) (hhi : n < 288)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 239) (lo := 264) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block14 {n : ℕ} (hlo : 288 ≤ n) (hhi : n < 312)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 239) (lo := 288) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block15 {n : ℕ} (hlo : 312 ≤ n) (hhi : n < 336)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 311) (lo := 312) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block16 {n : ℕ} (hlo : 336 ≤ n) (hhi : n < 360)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 311) (lo := 336) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block17 {n : ℕ} (hlo : 360 ≤ n) (hhi : n < 384)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 311) (lo := 360) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block18 {n : ℕ} (hlo : 384 ≤ n) (hhi : n < 408)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 311) (lo := 384) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block19 {n : ℕ} (hlo : 408 ≤ n) (hhi : n < 432)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 311) (lo := 408) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block20 {n : ℕ} (hlo : 432 ≤ n) (hhi : n < 456)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 431) (lo := 432) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block21 {n : ℕ} (hlo : 456 ≤ n) (hhi : n < 480)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 431) (lo := 456) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block22 {n : ℕ} (hlo : 480 ≤ n) (hhi : n < 504)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 479) (lo := 480) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block23 {n : ℕ} (hlo : 504 ≤ n) (hhi : n < 528)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 479) (lo := 504) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block24 {n : ℕ} (hlo : 528 ≤ n) (hhi : n < 552)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 479) (lo := 528) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block25 {n : ℕ} (hlo : 552 ≤ n) (hhi : n < 576)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 551) (lo := 552) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block26 {n : ℕ} (hlo : 576 ≤ n) (hhi : n < 600)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 551) (lo := 576) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block27 {n : ℕ} (hlo : 600 ≤ n) (hhi : n < 624)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 551) (lo := 600) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block28 {n : ℕ} (hlo : 624 ≤ n) (hhi : n < 648)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 551) (lo := 624) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block29 {n : ℕ} (hlo : 648 ≤ n) (hhi : n < 672)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 551) (lo := 648) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block30 {n : ℕ} (hlo : 672 ≤ n) (hhi : n < 696)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 671) (lo := 672) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block31 {n : ℕ} (hlo : 696 ≤ n) (hhi : n < 720)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 671) (lo := 696) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block32 {n : ℕ} (hlo : 720 ≤ n) (hhi : n < 744)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 719) (lo := 720) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block33 {n : ℕ} (hlo : 744 ≤ n) (hhi : n < 768)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 719) (lo := 744) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block34 {n : ℕ} (hlo : 768 ≤ n) (hhi : n < 792)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 719) (lo := 768) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block35 {n : ℕ} (hlo : 792 ≤ n) (hhi : n < 816)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 791) (lo := 792) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block36 {n : ℕ} (hlo : 816 ≤ n) (hhi : n < 840)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 791) (lo := 816) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block37 {n : ℕ} (hlo : 840 ≤ n) (hhi : n < 864)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 839) (lo := 840) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block38 {n : ℕ} (hlo : 864 ≤ n) (hhi : n < 888)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 839) (lo := 864) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block39 {n : ℕ} (hlo : 888 ≤ n) (hhi : n < 912)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 839) (lo := 888) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block40 {n : ℕ} (hlo : 912 ≤ n) (hhi : n < 936)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 839) (lo := 912) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block41 {n : ℕ} (hlo : 936 ≤ n) (hhi : n < 960)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 839) (lo := 936) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block42 {n : ℕ} (hlo : 960 ≤ n) (hhi : n < 984)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 959) (lo := 960) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block43 {n : ℕ} (hlo : 984 ≤ n) (hhi : n < 1008)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 959) (lo := 984) (len := 24) (by decide +kernel) hlo hhi hn h3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block44 {n : ℕ} (hlo : 1008 ≤ n) (hhi : n < 1025)
    (hn : IsTerm n) (h3 : n ≠ 3) : n % 8 = 7 :=
  block_sound (m := 959) (lo := 1008) (len := 17) (by decide +kernel) hlo hhi hn h3

set_option maxHeartbeats 4000000 in
private theorem finite_records {n : ℕ} (hn : IsTerm n) (h3 : n ≠ 3) (hb : n ≤ 1024) :
    n % 8 = 7 := by
  have hmin := hn.1.1
  by_cases h0 : n < 16
  · exact block0 (by omega) h0 hn h3
  by_cases h1 : n < 24
  · exact block1 (by omega) h1 hn h3
  by_cases h2 : n < 40
  · exact block2 (by omega) h2 hn h3
  by_cases h48 : n < 48
  · exact block3 (by omega) h48 hn h3
  by_cases h4 : n < 72
  · exact block4 (by omega) h4 hn h3
  by_cases h5 : n < 96
  · exact block5 (by omega) h5 hn h3
  by_cases h6 : n < 120
  · exact block6 (by omega) h6 hn h3
  by_cases h7 : n < 144
  · exact block7 (by omega) h7 hn h3
  by_cases h8 : n < 168
  · exact block8 (by omega) h8 hn h3
  by_cases h9 : n < 192
  · exact block9 (by omega) h9 hn h3
  by_cases h10 : n < 216
  · exact block10 (by omega) h10 hn h3
  by_cases h11 : n < 240
  · exact block11 (by omega) h11 hn h3
  by_cases h12 : n < 264
  · exact block12 (by omega) h12 hn h3
  by_cases h13 : n < 288
  · exact block13 (by omega) h13 hn h3
  by_cases h14 : n < 312
  · exact block14 (by omega) h14 hn h3
  by_cases h15 : n < 336
  · exact block15 (by omega) h15 hn h3
  by_cases h16 : n < 360
  · exact block16 (by omega) h16 hn h3
  by_cases h17 : n < 384
  · exact block17 (by omega) h17 hn h3
  by_cases h18 : n < 408
  · exact block18 (by omega) h18 hn h3
  by_cases h19 : n < 432
  · exact block19 (by omega) h19 hn h3
  by_cases h20 : n < 456
  · exact block20 (by omega) h20 hn h3
  by_cases h21 : n < 480
  · exact block21 (by omega) h21 hn h3
  by_cases h22 : n < 504
  · exact block22 (by omega) h22 hn h3
  by_cases h23 : n < 528
  · exact block23 (by omega) h23 hn h3
  by_cases h24 : n < 552
  · exact block24 (by omega) h24 hn h3
  by_cases h25 : n < 576
  · exact block25 (by omega) h25 hn h3
  by_cases h26 : n < 600
  · exact block26 (by omega) h26 hn h3
  by_cases h27 : n < 624
  · exact block27 (by omega) h27 hn h3
  by_cases h28 : n < 648
  · exact block28 (by omega) h28 hn h3
  by_cases h29 : n < 672
  · exact block29 (by omega) h29 hn h3
  by_cases h30 : n < 696
  · exact block30 (by omega) h30 hn h3
  by_cases h31 : n < 720
  · exact block31 (by omega) h31 hn h3
  by_cases h32 : n < 744
  · exact block32 (by omega) h32 hn h3
  by_cases h33 : n < 768
  · exact block33 (by omega) h33 hn h3
  by_cases h34 : n < 792
  · exact block34 (by omega) h34 hn h3
  by_cases h35 : n < 816
  · exact block35 (by omega) h35 hn h3
  by_cases h36 : n < 840
  · exact block36 (by omega) h36 hn h3
  by_cases h37 : n < 864
  · exact block37 (by omega) h37 hn h3
  by_cases h38 : n < 888
  · exact block38 (by omega) h38 hn h3
  by_cases h39 : n < 912
  · exact block39 (by omega) h39 hn h3
  by_cases h40 : n < 936
  · exact block40 (by omega) h40 hn h3
  by_cases h41 : n < 960
  · exact block41 (by omega) h41 hn h3
  by_cases h42 : n < 984
  · exact block42 (by omega) h42 hn h3
  by_cases h43 : n < 1008
  · exact block43 (by omega) h43 hn h3
  exact block44 (by omega) (by omega) hn h3

/-- The reduced count of a large even discriminant is matched by an earlier one. -/
def H1 : Prop := ∀ n : ℕ, 1024 < n → n % 4 = 0 →
  ∃ m, IsDisc m ∧ m < n ∧ count n ≤ count m

/-- The reduced count in residue three modulo eight is matched by an earlier one. -/
def H2 : Prop := ∀ n : ℕ, 1024 < n → n % 8 = 3 →
  ∃ m, IsDisc m ∧ m < n ∧ count n ≤ count m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225060.main := by
  intro h₁ h₂ n hn h3
  by_cases hb : n ≤ 1024
  · exact finite_records hn h3 hb
  by_contra h7
  have hmatch : ∃ m, IsDisc m ∧ m < n ∧ count n ≤ count m := by
    rcases hn.1.2 with h0 | h4
    · exact h₁ n (by omega) h0
    · exact h₂ n (by omega) (by omega)
  obtain ⟨m, hm, hlt, hle⟩ := hmatch
  rw [count_eq, count_eq] at hle
  exact (not_lt_of_ge hle) (hn.2 m hm hlt)

end OMA.R_oeis_a225060_R1
