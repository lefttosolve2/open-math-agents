import OMAReductions.R_oeis_a095812_R1

open OMA.S_oeis_a095812 OMA.R_oeis_a095812_R1

namespace OMA.S_oeis_a095812.H1Proof

def hasOddSmallP (n : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps =>
    if n % p == 0 then
      if (n / p) % p != 0 then true
      else hasOddSmallP n ps
    else hasOddSmallP n ps

def smallP : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83]

def countYZStep (step target : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, y, z, acc =>
    if z < y then acc
    else
      let s := y * y + z * z
      if s < target then
        if (y + 16 * step) * (y + 16 * step) + z * z < target then
          countYZStep step target fuel (y + 16 * step) z acc
        else if (y + 4 * step) * (y + 4 * step) + z * z < target then
          countYZStep step target fuel (y + 4 * step) z acc
        else countYZStep step target fuel (y + step) z acc
      else if target < s then
        if 16 * step ≤ z ∧ target < y * y + (z - 16 * step) * (z - 16 * step) then
          countYZStep step target fuel y (z - 16 * step) acc
        else if 4 * step ≤ z ∧ target < y * y + (z - 4 * step) * (z - 4 * step) then
          countYZStep step target fuel y (z - 4 * step) acc
        else countYZStep step target fuel y (z - step) acc
      else countYZStep step target fuel (y + step) (z - step) (acc + 1)

def decToSqrtStep (step target : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | fuel + 1, z => if z * z ≤ target then z else decToSqrtStep step target fuel (z - step)

def sumXStep (step m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, x, ztop, acc =>
    if m < 3 * (x * x) then acc
    else
      let rem := m - x * x
      let z0 := decToSqrtStep step rem (ztop + 1) ztop
      if hasOddSmallP rem smallP then
        sumXStep step m fuel (x + step) z0 acc
      else
        let c := countYZStep step rem (z0 + 2) x z0 0
        sumXStep step m fuel (x + step) z0 (acc + c)

def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtAux n fuel mid hi
      else isqrtAux n fuel lo mid

def rFast (m : ℕ) : ℕ :=
  let step := if m % 4 = 3 then 2 else 1
  let z0 := isqrtAux m 25 0 (m + 1)
  let z1 := if step = 2 ∧ z0 % 2 = 0 then z0 - 1 else z0
  sumXStep step m (z1 + 5) 1 z1 0

private lemma isqrtAux_spec (n : ℕ) :
    ∀ fuel lo hi, lo < hi → lo * lo ≤ n → n < hi * hi →
      let res := isqrtAux n fuel lo hi
      res * res ≤ n ∧ (hi - lo ≤ 2 ^ fuel → n < (res + 1) * (res + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hlo hhi
    refine ⟨hlo, fun hle => ?_⟩
    have heq : hi = lo + 1 := by omega
    rwa [heq] at hhi
  | succ fuel ih =>
    intro lo hi hlt hlo hhi
    dsimp only [isqrtAux]
    split_ifs with hclose hmid
    · refine ⟨hlo, fun _ => ?_⟩
      have heq : hi = lo + 1 := by omega
      rwa [heq] at hhi
    · have hmid_hi : (lo + hi) / 2 < hi := by omega
      obtain ⟨h1, h2⟩ := ih ((lo + hi) / 2) hi hmid_hi hmid hhi
      refine ⟨h1, fun hle => h2 ?_⟩
      rw [pow_succ'] at hle
      omega
    · have hlo_mid : lo < (lo + hi) / 2 := by omega
      have hmid_lt : n < ((lo + hi) / 2) * ((lo + hi) / 2) := Nat.lt_of_not_ge hmid
      obtain ⟨h1, h2⟩ := ih lo ((lo + hi) / 2) hlo_mid hlo hmid_lt
      refine ⟨h1, fun hle => h2 ?_⟩
      rw [pow_succ'] at hle
      omega

private lemma smallP_spec : ∀ p ∈ smallP, p.Prime ∧ p % 4 = 3 := by decide

private lemma sq_add_sq_dvd_of_dvd {p y z : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : p ∣ y * y + z * z) : p ∣ y ∧ p ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ((y : ZMod p) ^ 2 + (z : ZMod p) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    simpa [pow_two] using hd
  have aux : ∀ a b : ℕ, ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 → p ∣ a := by
    intro a b hab
    by_contra hna
    have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hsq : ((b : ZMod p) * (a : ZMod p)⁻¹) ^ 2 = -1 := by
      have h1 : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hab
      rw [mul_pow, h1, neg_mul, ← mul_pow, mul_inv_cancel₀ ha0, one_pow]
    have hne := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨_, by rw [← pow_two, hsq]⟩
    exact hne hp3
  exact ⟨aux y z hmod, aux z y (by rw [add_comm]; exact hmod)⟩

private lemma not_sq_add_sq_of_hasOddSmallP {n : ℕ} :
    ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime ∧ p % 4 = 3) → hasOddSmallP n ps = true →
      ∀ y z : ℕ, y * y + z * z ≠ n := by
  intro ps hps htrue y z heq
  induction ps with
  | nil => simp [hasOddSmallP] at htrue
  | cons p ps ih =>
    simp only [hasOddSmallP] at htrue
    split_ifs at htrue with h1 h2
    · obtain ⟨hp, hp3⟩ := hps p (by simp)
      have hd1 : p ∣ y * y + z * z := heq ▸ Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
      obtain ⟨⟨y', hy'⟩, ⟨z', hz'⟩⟩ := sq_add_sq_dvd_of_dvd hp hp3 hd1
      have hd2 : p * p ∣ n := ⟨y' * y' + z' * z', by rw [← heq, hy', hz']; ring⟩
      obtain ⟨k, hk⟩ := hd2
      have hdiv : n / p = p * k := by
        rw [hk, show p * p * k = p * (p * k) by ring, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv, Nat.mul_mod_right] at h2
      simp at h2
    · exact ih (fun q hq => hps q (by simp [hq])) htrue
    · exact ih (fun q hq => hps q (by simp [hq])) htrue

private lemma sq_mod4 (a : ℕ) : a * a % 4 = 0 ∨ a * a % 4 = 1 := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; ring_nf; omega
  · right; ring_nf; omega

private lemma even_sq_mod4 {a : ℕ} (ha : a % 2 ≠ 1) : a * a % 4 = 0 := by
  have ha0 : a % 2 = 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha0
  ring_nf
  omega

private lemma all_odd_of_mod4_eq_3 {m x y z : ℕ} (hm : m % 4 = 3)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = m) : x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have hx := sq_mod4 x
  have hy := sq_mod4 y
  have hz := sq_mod4 z
  simp only [pow_two] at heq
  have hx2 : x % 2 = 1 := by by_contra h; have := even_sq_mod4 h; omega
  have hy2 : y % 2 = 1 := by by_contra h; have := even_sq_mod4 h; omega
  have hz2 : z % 2 = 1 := by by_contra h; have := even_sq_mod4 h; omega
  exact ⟨hx2, hy2, hz2⟩

private def yzSet (step target lo hi : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc lo hi ×ˢ Finset.Icc lo hi).filter fun p =>
    p.1 ≤ p.2 ∧ p.1 * p.1 + p.2 * p.2 = target ∧ (step = 2 → p.1 % 2 = 1 ∧ p.2 % 2 = 1)

private lemma step_lt_skip {target y y' z : ℕ} (hlt : y' * y' + z * z < target) :
    ∀ a b, y ≤ a → a ≤ y' → a ≤ b → b ≤ z → a * a + b * b ≠ target := by
  intro a b _ hay _ hbz hab
  have h1 : a * a ≤ y' * y' := Nat.mul_le_mul hay hay
  have h2 : b * b ≤ z * z := Nat.mul_le_mul hbz hbz
  omega

private lemma step_gt_skip {target y z z' : ℕ} (hgt : target < y * y + z' * z') :
    ∀ a b, y ≤ a → a ≤ b → z' ≤ b → b ≤ z → a * a + b * b ≠ target := by
  intro a b hya _ hzb _ hab
  have h1 : y * y ≤ a * a := Nat.mul_le_mul hya hya
  have h2 : z' * z' ≤ b * b := Nat.mul_le_mul hzb hzb
  omega

private lemma countYZStep_spec (step target : ℕ) (hstep : step = 1 ∨ step = 2) :
    ∀ fuel lo hi y z acc,
      lo ≤ y → z ≤ hi →
      (step = 2 → y % 2 = 1) →
      (step = 2 → z < y ∨ z % 2 = 1) →
      (y ≤ z → z + 1 ≤ y + fuel) →
      (∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (step = 2 → a % 2 = 1 ∧ b % 2 = 1) →
        a * a + b * b = target → y ≤ a ∧ b ≤ z) →
      countYZStep step target fuel y z acc = acc + (yzSet step target lo hi).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi y z acc _ _ _ _ hfuel hcov
    have hlt : z < y := by
      by_contra hle
      have := hfuel (Nat.le_of_not_lt hle)
      omega
    simp only [countYZStep]
    have hempty : yzSet step target lo hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      simp only [yzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      obtain ⟨⟨⟨hla, _⟩, ⟨_, hbh⟩⟩, hle, heq, hpar⟩ := hab
      have := hcov a b hla hle hbh hpar heq
      omega
    rw [hempty, Finset.card_empty, add_zero]
  | succ fuel ih =>
    intro lo hi y z acc hlo hhi hpy hpz hfuel hcov
    dsimp only [countYZStep]
    split_ifs with hzy hlt hj16 hj4 hgt hgz16 hgz4
    · have hempty : yzSet step target lo hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨a, b⟩ hab
        simp only [yzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
        obtain ⟨⟨⟨hla, _⟩, ⟨_, hbh⟩⟩, hle, heq, hpar⟩ := hab
        have := hcov a b hla hle hbh hpar heq
        omega
      rw [hempty, Finset.card_empty, add_zero]
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      refine ih lo hi (y + 16 * step) z acc (by omega) hhi
        (fun hs => by have := hpy hs; omega) (fun hs => (hpz hs).imp (fun h => by omega) id)
        (fun h => by have := hfuel hyz; omega) ?_
      intro a b hla hab hbh hpar heq
      obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
      refine ⟨?_, hbz⟩
      by_contra hlt_a
      exact step_lt_skip hj16 a b hya (by omega) hab hbz heq
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      refine ih lo hi (y + 4 * step) z acc (by omega) hhi
        (fun hs => by have := hpy hs; omega) (fun hs => (hpz hs).imp (fun h => by omega) id)
        (fun h => by have := hfuel hyz; omega) ?_
      intro a b hla hab hbh hpar heq
      obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
      refine ⟨?_, hbz⟩
      by_contra hlt_a
      exact step_lt_skip hj4 a b hya (by omega) hab hbz heq
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      refine ih lo hi (y + step) z acc (by omega) hhi
        (fun hs => by have := hpy hs; omega) (fun hs => (hpz hs).imp (fun h => by omega) id)
        (fun h => by have := hfuel hyz; omega) ?_
      intro a b hla hab hbh hpar heq
      obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
      refine ⟨?_, hbz⟩
      by_contra hlt_a
      have ha_eq : a = y := by
        rcases hstep with rfl | rfl
        · omega
        · obtain ⟨ha1, _⟩ := hpar rfl
          have := hpy rfl
          omega
      rw [ha_eq] at hab heq
      exact step_lt_skip hlt y b (le_refl _) (le_refl _) hab hbz heq
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      refine ih lo hi y (z - 16 * step) acc hlo (by omega) hpy
        (fun hs => Or.inr (by rcases hpz hs with h | h <;> omega))
        (fun h => by have := hfuel hyz; omega) ?_
      intro a b hla hab hbh hpar heq
      obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
      refine ⟨hya, ?_⟩
      by_contra hgt_b
      exact step_gt_skip hgz16.2 a b hya hab (by omega) hbz heq
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      refine ih lo hi y (z - 4 * step) acc hlo (by omega) hpy
        (fun hs => Or.inr (by rcases hpz hs with h | h <;> omega))
        (fun h => by have := hfuel hyz; omega) ?_
      intro a b hla hab hbh hpar heq
      obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
      refine ⟨hya, ?_⟩
      by_contra hgt_b
      exact step_gt_skip hgz4.2 a b hya hab (by omega) hbz heq
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      have hzpos : 0 < z := by
        by_contra hz0
        have hze : z = 0 := by omega
        have hye : y = 0 := by omega
        rw [hze, hye] at hgt
        simp at hgt
      refine ih lo hi y (z - step) acc hlo (by omega) hpy
        (fun hs => by
          rcases hpz hs with h | h
          · omega
          · by_cases hz2 : z < 2
            · left; have := hpy hs; omega
            · right; omega)
        (fun h => by have := hfuel hyz; omega) ?_
      intro a b hla hab hbh hpar heq
      obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
      refine ⟨hya, ?_⟩
      by_contra hgt_b
      have hb_eq : b = z := by
        rcases hstep with rfl | rfl
        · omega
        · obtain ⟨_, hb1⟩ := hpar rfl
          rcases hpz rfl with h | hz1 <;> omega
      rw [hb_eq] at hab heq
      exact step_gt_skip hgt a z hya hab (le_refl _) (le_refl _) heq
    · have hyz : y ≤ z := Nat.le_of_not_lt hzy
      have heq_yz : y * y + z * z = target := by omega
      have hsub := ih (y + step) (z - step) (y + step) (z - step) (acc + 1)
        (le_refl _) (le_refl _)
        (fun hs => by have := hpy hs; omega)
        (fun hs => by
          rcases hpz hs with h | h
          · omega
          · by_cases hz3 : z < 3
            · left; have := hpy hs; omega
            · right; omega)
        (fun h => by have := hfuel hyz; omega)
        (fun a b hla _ hbh _ _ => ⟨hla, hbh⟩)
      rw [hsub]
      have hset : yzSet step target lo hi = insert (y, z) (yzSet step target (y + step) (z - step)) := by
        ext ⟨a, b⟩
        simp only [yzSet, Finset.mem_insert, Prod.mk.injEq, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hla, _⟩, ⟨_, hbh⟩⟩, hab, heq, hpar⟩
          obtain ⟨hya, hbz⟩ := hcov a b hla hab hbh hpar heq
          by_cases ha : a = y
          · rw [ha] at heq
            have hb : b = z := by
              by_contra hne
              have hlt_b : b < z := lt_of_le_of_ne hbz hne
              have : y * y + b * b < y * y + z * z := by nlinarith
              omega
            left; exact ⟨ha, hb⟩
          · by_cases hb : b = z
            · rw [hb] at heq
              have hlt_a : y < a := lt_of_le_of_ne hya (Ne.symm ha)
              have : y * y + z * z < a * a + z * z := by nlinarith
              omega
            · right
              have ha' : y + step ≤ a := by
                rcases hstep with rfl | rfl
                · omega
                · obtain ⟨ha1, _⟩ := hpar rfl
                  have := hpy rfl
                  omega
              have hb' : b ≤ z - step := by
                rcases hstep with rfl | rfl
                · omega
                · obtain ⟨_, hb1⟩ := hpar rfl
                  rcases hpz rfl with h | hz1 <;> omega
              refine ⟨⟨⟨ha', by omega⟩, ⟨by omega, hb'⟩⟩, hab, heq, hpar⟩
        · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hab, heq, hpar⟩)
          · refine ⟨⟨⟨hlo, by omega⟩, ⟨by omega, hhi⟩⟩, hyz, heq_yz, fun hs => ⟨hpy hs, ?_⟩⟩
            rcases hpz hs with h | h <;> omega
          · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hab, heq, hpar⟩
      have hnotmem : (y, z) ∉ yzSet step target (y + step) (z - step) := by
        simp only [yzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        rintro ⟨⟨⟨h1, _⟩, _⟩, _⟩
        omega
      rw [hset, Finset.card_insert_of_notMem hnotmem]
      omega

private lemma decToSqrtStep_spec (step target : ℕ) (hstep : step = 1 ∨ step = 2)
    (htarg : 1 ≤ target) :
    ∀ fuel z,
      (step = 2 → z % 2 = 1) →
      (∀ b, b * b ≤ target → (step = 2 → b % 2 = 1) → b ≤ z) →
      z ≤ fuel →
      let z0 := decToSqrtStep step target fuel z
      z0 * z0 ≤ target ∧
      z0 ≤ z ∧
      (step = 2 → z0 % 2 = 1) ∧
      (∀ b, b * b ≤ target → (step = 2 → b % 2 = 1) → b ≤ z0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro z hpz hcov hle
    have hz0 : z = 0 := by omega
    subst hz0
    exact ⟨Nat.zero_le _, le_refl _, hpz, hcov⟩
  | succ fuel ih =>
    intro z hpz hcov hfuel
    dsimp only [decToSqrtStep]
    split_ifs with hle
    · exact ⟨hle, le_refl _, hpz, hcov⟩
    · have hgt : target < z * z := Nat.lt_of_not_ge hle
      have hz2 : step = 2 → 2 ≤ z := by
        intro hs
        have := hpz hs
        by_contra hlt
        have : z = 1 := by omega
        subst this
        omega
      have hz1 : 1 ≤ z := by
        by_contra hlt
        have : z = 0 := by omega
        subst this; omega
      have hpz' : step = 2 → (z - step) % 2 = 1 := by
        intro hs
        have := hpz hs
        have := hz2 hs
        omega
      have hcov' : ∀ b, b * b ≤ target → (step = 2 → b % 2 = 1) → b ≤ z - step := by
        intro b hb hpb
        have hbz := hcov b hb hpb
        have hne : b ≠ z := by rintro rfl; omega
        rcases hstep with rfl | rfl
        · omega
        · have hb1 := hpb rfl
          have hzodd := hpz rfl
          omega
      have hfuel' : z - step ≤ fuel := by rcases hstep with rfl | rfl <;> omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (z - step) hpz' hcov' hfuel'
      exact ⟨h1, by omega, h3, h4⟩

private def xSet (m lo hi : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc lo hi ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m

private lemma xSet_empty_of_gt {m x : ℕ} (hgt : m < 3 * (x * x)) : xSet m x m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a, y, z⟩ ht
  simp only [xSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
  obtain ⟨⟨⟨hxa, _⟩, _⟩, hay, hyz, heq⟩ := ht
  simp only [pow_two] at heq
  nlinarith

private lemma sumXStep_spec (step m : ℕ) (hstep : step = 1 ∨ step = 2) (hm4 : step = 2 → m % 4 = 3) :
    ∀ fuel x ztop acc,
      1 ≤ x →
      (step = 2 → x % 2 = 1) →
      (∀ b, b * b ≤ m - x * x → (step = 2 → b % 2 = 1) → b ≤ ztop) →
      (step = 2 → ztop % 2 = 1) →
      ztop ≤ m →
      (∀ b, 3 * (b * b) ≤ m → b < x + fuel) →
      sumXStep step m fuel x ztop acc = acc + (xSet m x m).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro x ztop acc _ _ _ _ _ hfuel
    have hgt : m < 3 * (x * x) := by
      by_contra hle
      have := hfuel x (Nat.le_of_not_lt hle)
      omega
    simp only [sumXStep, xSet_empty_of_gt hgt, Finset.card_empty, add_zero]
  | succ fuel ih =>
    intro x ztop acc hx1 hpx hztop hpz hztop_le hfuel
    dsimp only [sumXStep]
    split_ifs with hgt hsmall
    · rw [xSet_empty_of_gt hgt, Finset.card_empty, add_zero]
    · have hle : 3 * (x * x) ≤ m := Nat.le_of_not_lt hgt
      have hxx : 1 ≤ x * x := Nat.mul_pos hx1 hx1
      have hrem2 : 1 ≤ m - x * x := by omega
      obtain ⟨hz0_sq, hz0_le, hpz0, hcov0⟩ :=
        decToSqrtStep_spec step (m - x * x) hstep hrem2 (ztop + 1) ztop hpz
          hztop (Nat.le_succ _)
      have hnext_cov : ∀ b, b * b ≤ m - (x + step) * (x + step) →
          (step = 2 → b % 2 = 1) → b ≤ decToSqrtStep step (m - x * x) (ztop + 1) ztop := by
        intro b hb hpb
        exact hcov0 b (le_trans hb (Nat.sub_le_sub_left (by nlinarith) m)) hpb
      have hrec := ih (x + step) (decToSqrtStep step (m - x * x) (ztop + 1) ztop) acc
        (by omega) (fun hs => by have := hpx hs; omega) hnext_cov hpz0 (le_trans hz0_le hztop_le)
        (fun b hb => by have := hfuel b hb; omega)
      rw [hrec]
      have hno : ∀ y z, y * y + z * z ≠ m - x * x :=
        not_sq_add_sq_of_hasOddSmallP smallP smallP_spec hsmall
      have hset : xSet m x m = xSet m (x + step) m := by
        ext ⟨a, y, z⟩
        simp only [xSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hxa, ham⟩, hy, hz⟩, hay, hyz, heq⟩
          have hne : a ≠ x := by
            rintro rfl
            apply hno y z
            simp only [pow_two] at heq
            omega
          have ha' : x + step ≤ a := by
            rcases hstep with rfl | rfl
            · omega
            · have ha_odd := (all_odd_of_mod4_eq_3 (hm4 rfl) heq).1
              have hx_odd := hpx rfl
              omega
          exact ⟨⟨⟨ha', ham⟩, hy, hz⟩, hay, hyz, heq⟩
        · rintro ⟨⟨⟨ha', ham⟩, hy, hz⟩, hay, hyz, heq⟩
          exact ⟨⟨⟨by omega, ham⟩, hy, hz⟩, hay, hyz, heq⟩
      rw [hset]
    · have hle : 3 * (x * x) ≤ m := Nat.le_of_not_lt hgt
      have hxx : 1 ≤ x * x := Nat.mul_pos hx1 hx1
      have hrem2 : 1 ≤ m - x * x := by omega
      let z0 := decToSqrtStep step (m - x * x) (ztop + 1) ztop
      obtain ⟨hz0_sq, hz0_le, hpz0, hcov0⟩ :=
        decToSqrtStep_spec step (m - x * x) hstep hrem2 (ztop + 1) ztop hpz
          hztop (Nat.le_succ _)
      have hc : countYZStep step (m - x * x) (z0 + 2) x z0 0 =
          (yzSet step (m - x * x) x z0).card := by
        rw [countYZStep_spec step (m - x * x) hstep (z0 + 2) x z0 x z0 0
          (le_refl _) (le_refl _) hpx (fun hs => Or.inr (hpz0 hs))
          (fun _ => by omega) (fun a b hla _ hbh _ _ => ⟨hla, hbh⟩)]
        ring
      have hnext_cov : ∀ b, b * b ≤ m - (x + step) * (x + step) →
          (step = 2 → b % 2 = 1) → b ≤ z0 := by
        intro b hb hpb
        exact hcov0 b (le_trans hb (Nat.sub_le_sub_left (by nlinarith) m)) hpb
      have hrec := ih (x + step) z0 (acc + countYZStep step (m - x * x) (z0 + 2) x z0 0)
        (by omega) (fun hs => by have := hpx hs; omega) hnext_cov hpz0 (le_trans hz0_le hztop_le)
        (fun b hb => by have := hfuel b hb; omega)
      rw [hrec, hc]
      let headSet := (xSet m x m).filter (fun t => t.1 = x)
      let tailSet := xSet m (x + step) m
      have hpart : xSet m x m = headSet ∪ tailSet := by
        ext ⟨a, y, z⟩
        simp only [headSet, tailSet, xSet, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hxa, ham⟩, hy, hz⟩, hay, hyz, heq⟩
          by_cases hax : a = x
          · left; exact ⟨⟨⟨⟨hxa, ham⟩, hy, hz⟩, hay, hyz, heq⟩, hax⟩
          · right
            have ha' : x + step ≤ a := by
              rcases hstep with rfl | rfl
              · omega
              · have ha_odd := (all_odd_of_mod4_eq_3 (hm4 rfl) heq).1
                have hx_odd := hpx rfl
                omega
            exact ⟨⟨⟨ha', ham⟩, hy, hz⟩, hay, hyz, heq⟩
        · rintro (⟨hmem, _⟩ | ⟨⟨⟨ha', ham⟩, hy, hz⟩, hay, hyz, heq⟩)
          · exact hmem
          · exact ⟨⟨⟨by omega, ham⟩, hy, hz⟩, hay, hyz, heq⟩
      have hdisj : Disjoint headSet tailSet := by
        rw [Finset.disjoint_left]
        rintro ⟨a, y, z⟩ h1 h2
        simp only [headSet, tailSet, xSet, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at h1 h2
        omega
      have hhead_card : headSet.card = (yzSet step (m - x * x) x z0).card := by
        refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
        · rintro ⟨a, y, z⟩ ha
          simp only [headSet, xSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
          obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hay, hyz, heq⟩, hax⟩ := ha
          rw [hax] at heq
          simp only [yzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have heq' : y * y + z * z = m - x * x := by
            simp only [pow_two] at heq
            omega
          have hpar : step = 2 → y % 2 = 1 ∧ z % 2 = 1 := by
            intro hs
            have hodd := all_odd_of_mod4_eq_3 (hm4 hs) heq
            exact ⟨hodd.2.1, hodd.2.2⟩
          have hz_le : z ≤ z0 := by
            refine hcov0 z ?_ (fun hs => (hpar hs).2)
            have : y * y ≥ 0 := Nat.zero_le _
            omega
          exact ⟨⟨⟨hax ▸ hay, by omega⟩, ⟨by omega, hz_le⟩⟩, hyz, heq', hpar⟩
        · rintro ⟨a1, y1, z1⟩ ha1 ⟨a2, y2, z2⟩ ha2 h
          simp only [headSet, Finset.mem_filter] at ha1 ha2
          simp only [Prod.mk.injEq] at h
          rcases ha1 with ⟨_, rfl⟩
          rcases ha2 with ⟨_, rfl⟩
          simp [h.1, h.2]
        · rintro ⟨y, z⟩ hp
          simp only [yzSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          obtain ⟨⟨⟨hxy, hyz0⟩, ⟨hxz, hzz0⟩⟩, hyz, heq, _⟩ := hp
          have hxm : x ≤ m := by nlinarith
          have hym : y ≤ m := by omega
          have hzm : z ≤ m := by omega
          refine ⟨(x, y, z), ?_, rfl⟩
          simp only [headSet, xSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨⟨⟨le_refl _, hxm⟩, ⟨by omega, hym⟩, ⟨by omega, hzm⟩⟩, hxy, hyz, ?_⟩, trivial⟩
          simp only [pow_two]
          omega
      dsimp only [z0] at hhead_card
      rw [hpart, Finset.card_union_of_disjoint hdisj, hhead_card]
      ring

private lemma rFast_eq_r {m : ℕ} (hm0 : 0 < m) (hm_lt : m + 1 ≤ 2 ^ 25) : rFast m = r m := by
  dsimp only [rFast]
  let step := if m % 4 = 3 then 2 else 1
  let z0 := isqrtAux m 25 0 (m + 1)
  let z1 := if step = 2 ∧ z0 % 2 = 0 then z0 - 1 else z0
  have hstep : step = 1 ∨ step = 2 := by dsimp [step]; split_ifs <;> simp
  have hm4 : step = 2 → m % 4 = 3 := by dsimp [step]; split_ifs with h <;> intro hs <;> simp_all
  obtain ⟨hz0_sq, hz0_succ⟩ := isqrtAux_spec m 25 0 (m + 1) (by omega) (by simp)
    (by nlinarith)
  have hz0_lt : m < (z0 + 1) * (z0 + 1) := hz0_succ (by simpa using hm_lt)
  have hz0_pos : 0 < z0 := by
    by_contra h0
    have hz0_eq : z0 = 0 := by omega
    rw [hz0_eq] at hz0_lt
    omega
  have hz0_le : z0 ≤ m := by
    by_contra hgt
    have h1 : m + 1 ≤ z0 := by omega
    have h2 : (m + 1) * (m + 1) ≤ z0 * z0 := Nat.mul_le_mul h1 h1
    change z0 * z0 ≤ m at hz0_sq
    nlinarith
  have hz1_le : z1 ≤ m := by dsimp [z1]; split_ifs <;> omega
  have hz1_par : step = 2 → z1 % 2 = 1 := by
    intro hs
    dsimp [z1]
    split_ifs with h
    · omega
    · have : z0 % 2 ≠ 0 := fun h0 => h ⟨hs, h0⟩
      omega
  have hz1_cov : ∀ b, b * b ≤ m - 1 * 1 → (step = 2 → b % 2 = 1) → b ≤ z1 := by
    intro b hb hpb
    have hbm : b * b ≤ m := le_trans hb (Nat.sub_le _ _)
    have hbz0 : b ≤ z0 := by
      by_contra hgt
      have h1 : z0 + 1 ≤ b := by omega
      have h2 : (z0 + 1) * (z0 + 1) ≤ b * b := Nat.mul_le_mul h1 h1
      omega
    dsimp [z1]
    split_ifs with h
    · have hb1 := hpb h.1
      have hne : b ≠ z0 := by intro heq; rw [heq] at hb1; omega
      omega
    · exact hbz0
  have hfuel : ∀ b, 3 * (b * b) ≤ m → b < 1 + (z1 + 5) := by
    intro b hb
    have hbm : b * b ≤ m := by omega
    have hbz0 : b ≤ z0 := by
      by_contra hgt
      have h1 : z0 + 1 ≤ b := by omega
      have h2 : (z0 + 1) * (z0 + 1) ≤ b * b := Nat.mul_le_mul h1 h1
      omega
    dsimp [z1]
    split_ifs <;> omega
  rw [sumXStep_spec step m hstep hm4 (z1 + 5) 1 z1 0 (le_refl _) (fun _ => rfl)
    hz1_cov hz1_par hz1_le hfuel, zero_add]
  rfl

private def checkRange (lo len : ℕ) : Bool :=
  ((List.range len).map (· + lo)).all fun i =>
    let m := vals.getD i 0
    m % 4 != 0 && rFast m == i + 1

set_option maxRecDepth 4096 in
private lemma check_0 : checkRange 0 10 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private lemma check_1 : checkRange 10 5 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private lemma check_2 : checkRange 15 5 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private lemma check_3 : checkRange 20 4 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private lemma check_4 : checkRange 24 4 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private lemma check_5 : checkRange 28 3 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private lemma check_6 : checkRange 31 3 = true := by decide

private lemma checkRange_true {lo len i : ℕ} (h : checkRange lo len = true)
    (hlo : lo ≤ i) (hi : i < lo + len) :
    (vals.getD i 0) % 4 ≠ 0 ∧ rFast (vals.getD i 0) = i + 1 := by
  have hall := List.all_eq_true.mp h i (List.mem_map.mpr ⟨i - lo, List.mem_range.mpr (by omega), by omega⟩)
  simpa [Bool.and_eq_true, bne_iff_ne] using hall

private lemma vals_bounds :
    vals.all (fun m => 0 < m && m + 1 ≤ 2 ^ 25) = true := by decide

private lemma vals_len : vals.length = 34 := by decide

end OMA.S_oeis_a095812.H1Proof

open OMA.S_oeis_a095812 OMA.R_oeis_a095812_R1 OMA.S_oeis_a095812.H1Proof

theorem OMA.solution : OMA.R_oeis_a095812_R1.H1 := by
  intro i hi
  rw [vals_len] at hi
  have hm_bounds : 0 < vals.getD i 0 ∧ vals.getD i 0 + 1 ≤ 2 ^ 25 := by
    have hmem : vals.getD i 0 ∈ vals := by
      have hlen : i < vals.length := by rw [vals_len]; exact hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.getElem_mem]
    have hall := List.all_eq_true.mp vals_bounds (vals.getD i 0) hmem
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hall
  have hcheck : (vals.getD i 0) % 4 ≠ 0 ∧ rFast (vals.getD i 0) = i + 1 := by
    by_cases h0 : i < 10
    · exact checkRange_true check_0 (by omega) h0
    · by_cases h1 : i < 15
      · exact checkRange_true check_1 (by omega) h1
      · by_cases h2 : i < 20
        · exact checkRange_true check_2 (by omega) h2
        · by_cases h3 : i < 24
          · exact checkRange_true check_3 (by omega) h3
          · by_cases h4 : i < 28
            · exact checkRange_true check_4 (by omega) h4
            · by_cases h5 : i < 31
              · exact checkRange_true check_5 (by omega) h5
              · exact checkRange_true check_6 (by omega) hi
  refine ⟨fun hd => hcheck.1 (Nat.mod_eq_zero_of_dvd hd), ?_⟩
  rw [← rFast_eq_r hm_bounds.1 hm_bounds.2]
  exact hcheck.2
