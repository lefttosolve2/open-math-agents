import OMAReductions.R_oeis_a333456_R2

/-!
# Selecting primes for the Niven divisor-count conjecture

This proves H2 of oeis-a333456.R2. Encode short, low-digit-sum
integers by compositions. Unique prime factorization then bounds
the number of bad subsets, and counting their possible extensions
leaves at least one admissible selection of the requested size.

Source: https://oeis.org/A333456
Credit: @DoyeonKim3604
-/

namespace OMA.A333456Counting
open Finset

private theorem sum_succ (xs : List ℕ) :
    (xs.map Nat.succ).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-- An integer with at most K decimal digits and digit sum at most B
injects into the ordered compositions of K+B+1. -/
theorem low_digit_count (K B : ℕ) :
    ((Finset.range (10^K)).filter (fun v => (Nat.digits 10 v).sum ≤ B)).card ≤ 2^(K+B) := by
  let D := (Finset.range (10^K)).filter (fun v => (Nat.digits 10 v).sum ≤ B)
  let encode (v : {x // x ∈ D}) : Composition (K+B+1) := by
    let digits := Nat.digits 10 v.val
    have hm := mem_filter.mp v.property
    have len : digits.length ≤ K :=
      (Nat.digits_length_le_iff (b:=10) (by decide) v.val).mpr (mem_range.mp hm.1)
    have small : digits.sum ≤ B := hm.2
    let fill := K+B+1-(digits.map Nat.succ).sum
    have hp : 0 < fill := by dsimp [fill]; rw [sum_succ]; omega
    refine ⟨digits.map Nat.succ ++ [fill], ?_, ?_⟩
    · intro i hi
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi
      rcases hi with ⟨j,hj,rfl⟩ | rfl
      · exact Nat.succ_pos _
      · exact hp
    · simp only [List.sum_append, List.sum_singleton,fill,sum_succ]
      omega
  have injective : Function.Injective encode := by
    intro a b eqC
    have eqD := congrArg (fun c : Composition (K+B+1) => c.blocks.dropLast.map Nat.pred) eqC
    have digits : Nat.digits 10 a.val = Nat.digits 10 b.val := by
      simpa [encode,List.map_map,Function.comp_def] using eqD
    apply Subtype.ext
    exact Nat.digits_inj_iff.mp digits
  have sized := Fintype.card_le_of_injective encode injective
  simpa [D,composition_card] using sized


/-- For m possible prime factors there is an exponential saving against the
whole range.  The exponent 72 clears the rational exponent in the paper. -/
theorem product_digit_saving (B L m : ℕ) (hm : 2 ≤ m) (hL : 2*B ≤ 9*L) :
    ((Finset.range ((10^L)^m)).filter (fun v => (Nat.digits 10 v).sum ≤ B)).card ^ 72 *
        2^(m*B) ≤ ((10^L)^m)^72 := by
  have hmB : 2*B ≤ m*B := Nat.mul_le_mul_right B hm
  have hmL : 2*(m*B) ≤ 9*(L*m) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right m hL
  have hnum : 16*(72*(L*m+B)+m*B) ≤ 53*(72*(L*m)) := by omega
  have hmain : 2^(72*(L*m+B)+m*B) ≤ 10^((L*m)*72) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (16 : ℕ) ≠ 0)).mp
    calc
      (2^(72*(L*m+B)+m*B))^16 = 2^(16*(72*(L*m+B)+m*B)) := by
        rw [← pow_mul]; congr 1; ring
      _ ≤ 2^(53*(72*(L*m))) := Nat.pow_le_pow_right (by decide) hnum
      _ = ((2:ℕ)^53)^(72*(L*m)) := pow_mul _ _ _
      _ ≤ ((10:ℕ)^16)^(72*(L*m)) := Nat.pow_le_pow_left (by decide) _
      _ = (10^((L*m)*72))^16 := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hc := low_digit_count (L*m) B
  rw [pow_mul] at hc
  calc
    _ ≤ (2^(L*m+B))^72 * 2^(m*B) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = 2^(72*(L*m+B)+m*B) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 10^((L*m)*72) := hmain
    _ = ((10^L)^m)^72 := by rw [pow_mul, pow_mul]

end OMA.A333456Counting
namespace OMA.A333456Selection
open Finset

set_option maxHeartbeats 1000000 in
private theorem coarse (h : ℕ) (hh : 100 ≤ h) : 1000*(h+1)^2 ≤ 10^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih => rw [show h+1 = h+1 by rfl, Nat.pow_succ 10 h]; nlinarith

set_option maxHeartbeats 1000000 in
private theorem power_two (h : ℕ) (hh : 100 ≤ h) : 4*h+8 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih => rw [pow_succ]; omega

set_option maxHeartbeats 1000000 in
private theorem big_saving (h : ℕ) (hh : 100 ≤ h) :
    (100*(10^h)^2 * 2^(4*h^2))^72 ≤ 2^(10^h) := by
  have hb : 10^h ≤ 2^(4*h) := by
    rw [Nat.mul_comm 4 h, pow_mul]; exact Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) _ |>.trans_eq (by rw [← pow_mul, Nat.mul_comm, pow_mul])
  have hx : 100*(10^h)^2 * 2^(4*h^2) ≤ 2^(7+8*h+4*h^2) := by
    calc
      _ ≤ 2^7 * (2^(4*h))^2 * 2^(4*h^2) := by gcongr; norm_num
      _ = _ := by rw [←pow_mul, ←pow_add, ←pow_add]; congr 1; ring
  calc
    _ ≤ (2^(7+8*h+4*h^2))^72 := Nat.pow_le_pow_left hx _
    _ ≤ _ := by rw [←pow_mul]; apply Nat.pow_le_pow_right (by decide); nlinarith [coarse h hh]

private abbrev low (U B m : ℕ) :=
  ((range (U^m)).filter (fun v => (Nat.digits 10 v).sum ≤ B)).card

set_option maxHeartbeats 1000000 in
private theorem bad_count {A : Finset ℕ} {U B m : ℕ} (hA : ∀ p ∈ A, p.Prime ∧ p < U)
    (hm : 0 < m) :
    ((A.powersetCard m).filter (fun T => (Nat.digits 10 (∏ q ∈ T,q)).sum ≤ B)).card ≤ low U B m := by
  classical
  apply Finset.card_le_card_of_injOn (fun T => ∏ q ∈ T,q)
  · intro T ht
    obtain ⟨ht,hsmall⟩ := mem_filter.mp ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hsmall⟩
    calc
      _ < ∏ _ ∈ T,U := by
        apply Finset.prod_lt_prod
        · intro p hp; exact (hA p (hsub hp)).1.pos
        · intro p hp; exact (hA p (hsub hp)).2.le
        · obtain ⟨p,hp⟩ := Finset.card_pos.mp (hcard.symm ▸ hm)
          exact ⟨p,hp,(hA p (hsub hp)).2⟩
      _ = _ := by simp [hcard]
  · intro T ht R hr heq
    have recov (Q : Finset ℕ) (hq : Q ∈ A.powersetCard m) :
        Nat.primeFactors (∏ p ∈ Q, p) = Q :=
      Nat.primeFactors_prod (fun p hp => (hA p ((mem_powersetCard.mp hq).1 hp)).1)
    simpa only [recov T (mem_filter.mp ht).1, recov R (mem_filter.mp hr).1] using congrArg Nat.primeFactors heq


set_option maxHeartbeats 1000000 in
private theorem lower_choose (a j : ℕ) (hj : 2*j ≤ a) :
    a^j ≤ (2*j)^j * a.choose j := by
  have hx : a ≤ 2*(a+1-j) := by omega
  calc
    a^j ≤ (2*(a+1-j))^j := Nat.pow_le_pow_left hx _
    _ = 2^j*(a+1-j)^j := mul_pow _ _ _
    _ ≤ 2^j * a.descFactorial j := by gcongr; exact Nat.pow_sub_le_descFactorial _ _
    _ = 2^j * (j.factorial * a.choose j) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^j * (j^j * a.choose j) := by gcongr; exact Nat.factorial_le_pow _
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1000000 in
private theorem select_set {A : Finset ℕ} {j Z B U : ℕ}
    (hA : ∀ p ∈ A, p.Prime ∧ p < U)
    (hsize : 2*j ≤ A.card) (hZ : (j+1)*(2*j)^j < Z)
    (saving : ∀ m, 2 ≤ m → m ≤ j → low U B m * Z ≤ A.card^m) :
    ∃ S ⊆ A, S.card = j ∧ ∀ T ⊆ S, 2 ≤ T.card → B < (Nat.digits 10 (∏ q ∈ T,q)).sum := by
  classical
  let bad (m : ℕ) := (A.powersetCard m).filter (fun T => (Nat.digits 10 (∏ q ∈ T,q)).sum ≤ B)
  let completions (m : ℕ) (T : Finset ℕ) := (A.powersetCard (j-m)).image (fun R => T ∪ R)
  let layer (m : ℕ) := (bad m).biUnion (completions m)
  let sizes := Finset.Icc 2 j
  have layer_count (m : ℕ) (hm : m ∈ sizes) : (layer m).card * Z ≤ A.card^j := by
    obtain ⟨hm2,hmj⟩ := Finset.mem_Icc.mp hm
    have hc : (layer m).card ≤ (bad m).card * A.card^(j-m) := by
      apply Finset.card_biUnion_le_card_mul
      intro T _
      exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _)
    calc
      _ ≤ ((bad m).card * A.card^(j-m)) * Z := Nat.mul_le_mul_right Z hc
      _ = ((bad m).card * Z) * A.card^(j-m) := by ring
      _ ≤ (A.card^m) * A.card^(j-m) := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right Z (bad_count hA (by omega : 0 < m))).trans (saving m hm2 hmj)
      _ = _ := by rw [←pow_add, Nat.add_sub_of_le hmj]
  by_contra! no
  have cover : A.powersetCard j ⊆ sizes.biUnion layer := by
    intro S hS
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    obtain ⟨T,hTS,hm,hT⟩ := no S hsub hcard
    have hma : T.card ≤ j := hcard ▸ card_le_card hTS
    refine mem_biUnion.mpr ⟨T.card,mem_Icc.mpr ⟨hm,hma⟩,mem_biUnion.mpr ⟨T,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTS.trans hsub,rfl⟩,hT⟩
    · refine mem_image.mpr ⟨S \ T,mem_powersetCard.mpr ⟨(Finset.sdiff_subset).trans hsub,?_⟩,?_⟩
      · rw [card_sdiff_of_subset hTS,hcard]
      · exact Finset.union_sdiff_of_subset hTS
  have hu : (A.card.choose j) * Z ≤ (j+1)*A.card^j := by
    calc
      _ = (A.powersetCard j).card * Z := by rw [card_powersetCard]
      _ ≤ (sizes.biUnion layer).card * Z := by gcongr
      _ ≤ (∑ m ∈ sizes,(layer m).card) * Z := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ m ∈ sizes, (layer m).card * Z := Finset.sum_mul _ _ _
      _ ≤ ∑ _ ∈ sizes, A.card^j := Finset.sum_le_sum layer_count
      _ ≤ (j+1)*A.card^j := by simp [sizes, Nat.card_Icc]; gcongr; omega
  have posc := Nat.choose_pos (n := A.card) (k := j) (by omega)
  have hbad := hu.trans (Nat.mul_le_mul_left (j+1) (lower_choose _ _ hsize))
  have hop := Nat.mul_lt_mul_of_pos_right hZ posc
  nlinarith


set_option maxHeartbeats 1000000 in
theorem selection : OMA.R_oeis_a333456_R2.H2 := by
  intro h hh
  let B := 10^h
  let L := (2*B+8)/9
  let U := 10^L
  let Z := 2^(4*h^2)
  let C := 100*B^2
  change ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ p ≤ U) → U ≤ C*A.card → _
  intro A hA hcard j hj
  have hbpos : 0 < B := by dsimp [B]; positivity
  have hcpos : 0 < C := by dsimp [C]; positivity
  have hZpos : 0 < Z := by dsimp [Z]; positivity
  have hL : 2*B ≤ 9*L := by dsimp [L]; omega
  have huge : 1000*(h+1)^2 ≤ B := coarse h hh
  have hLbig : 7+8*h+4*h^2 ≤ L := by nlinarith
  have hLpos : 0 < L := by omega
  have hCZ : C*Z ≤ U := by
    have hb : B ≤ 2^(4*h) := by
      dsimp [B]; rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    calc
      _ ≤ 2^7*(2^(4*h))^2*2^(4*h^2) := by dsimp [C,Z]; gcongr; norm_num
      _ = 2^(7+8*h+4*h^2) := by rw [←pow_mul,←pow_add,←pow_add]; congr 1; ring
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hLbig
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have hZA : Z ≤ A.card := Nat.le_of_mul_le_mul_left (hCZ.trans hcard) hcpos
  have twoj : 2*j ≤ 2^h := by have := power_two h hh; omega
  have hsmall : 2*j ≤ A.card := by
    apply le_trans twoj
    apply le_trans _ hZA
    exact Nat.pow_le_pow_right (by decide) (by nlinarith : h ≤ 4*h^2)
  have hbudget : (j+1)*(2*j)^j < Z := by
    have hj' : j+1 ≤ 2^h := by have := power_two h hh; omega
    calc
      _ ≤ 2^h * (2^h)^j := Nat.mul_le_mul hj' (Nat.pow_le_pow_left twoj _)
      _ = 2^(h+h*j) := by rw [←pow_mul, ←pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left h hj] : h+h*j < 4*h^2)
  have hprime (p) (hp : p ∈ A) : Nat.Prime p ∧ p < U := by
    obtain ⟨prime,leU⟩ := hA p hp
    refine ⟨prime,lt_of_le_of_ne leU ?_⟩
    intro eq
    have two_dvd : 2 ∣ U := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hLpos.ne'
      dsimp [U]; rw [hl,pow_succ]; exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _
    have ep : p = 2 := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp (eq ▸ two_dvd) |>.symm
    have hten : 10 ≤ U := by simpa [U] using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ L by omega)
    omega
  apply select_set hprime hsmall hbudget
  intro m hm _
  have base_save : (C*Z)^72 ≤ 2^B := big_saving h hh
  have hs := OMA.A333456Counting.product_digit_saving B L m hm hL
  change (low U B m)^72 * 2^(m*B) ≤ (U^m)^72 at hs
  have hul : low U B m * (C*Z)^m ≤ U^m := by
    apply (Nat.pow_le_pow_iff_left (by decide : (72:ℕ) ≠ 0)).mp
    calc
      _ = (low U B m)^72 * ((C*Z)^72)^m := by rw [mul_pow,←pow_mul,←pow_mul]; congr 2; omega
      _ ≤ (low U B m)^72 * (2^B)^m := by gcongr
      _ = (low U B m)^72 * 2^(m*B) := by rw [←pow_mul, Nat.mul_comm B m]
      _ ≤ _ := hs
  have cancel : C^m * (low U B m * Z^m) ≤ C^m * A.card^m := by
    calc
      _ = low U B m * (C*Z)^m := by rw [mul_pow]; ring
      _ ≤ U^m := hul
      _ ≤ (C*A.card)^m := Nat.pow_le_pow_left hcard m
      _ = _ := mul_pow _ _ _
  have hlow := Nat.le_of_mul_le_mul_left cancel (pow_pos hcpos _)
  apply le_trans _ hlow
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hZpos (show 1 ≤ m by omega))

end OMA.A333456Selection

theorem OMA.solution : OMA.R_oeis_a333456_R2.H2 := OMA.A333456Selection.selection
