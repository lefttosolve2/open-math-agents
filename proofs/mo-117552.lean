import OMAStatements.S_mo_117552

namespace OMA.P_mo_117552

open OMA.S_mo_117552

/-! ### Part 1: Steinberg cross-section for `SL₃(K)` -/

private lemma steinberg_props {K : Type*} [CommRing K] (a b : K) :
    matDet (steinbergSec a b) = 1 ∧
    adjQuot (steinbergSec a b) = (a, b) ∧
    matDet (cyclicBasis (steinbergSec a b) vecE3) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matDet, steinbergSec]
  · refine Prod.ext ?_ ?_
    · simp [adjQuot, matTr, steinbergSec]
    · simp [adjQuot, matTr2, steinbergSec]
  · simp [matDet, cyclicBasis, matVec, steinbergSec, vecE3]

/-! ### Part 2: Cayley-Hamilton and regular conjugacy in `SL₃(K)` -/

private lemma cayley_hamilton {K : Type*} [CommRing K] (M : Mat3 K) (i j : Fin 3) :
    matMul M (matMul M M) i j - matTr M * matMul M M i j +
      matTr2 M * M i j - matDet M * matId i j = 0 := by
  rcases i with ⟨_ | _ | _ | ki, hki⟩
  · rcases j with ⟨_ | _ | _ | kj, hkj⟩
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · omega
  · rcases j with ⟨_ | _ | _ | kj, hkj⟩
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · omega
  · rcases j with ⟨_ | _ | _ | kj, hkj⟩
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · simp [matMul, matTr, matTr2, matDet, matId]; ring
    · omega
  · omega

private lemma cayley_hamilton_vec {K : Type*} [CommRing K]
    (M : Mat3 K) (v : Fin 3 → K) (i : Fin 3) :
    matVec M (matVec M (matVec M v)) i -
      matTr M * matVec M (matVec M v) i +
      matTr2 M * matVec M v i -
      matDet M * v i = 0 := by
  have h0 := cayley_hamilton M i 0
  have h1 := cayley_hamilton M i 1
  have h2 := cayley_hamilton M i 2
  have hcomb :
      (matMul M (matMul M M) i 0 - matTr M * matMul M M i 0 +
        matTr2 M * M i 0 - matDet M * matId i 0) * v 0 +
      (matMul M (matMul M M) i 1 - matTr M * matMul M M i 1 +
        matTr2 M * M i 1 - matDet M * matId i 1) * v 1 +
      (matMul M (matMul M M) i 2 - matTr M * matMul M M i 2 +
        matTr2 M * M i 2 - matDet M * matId i 2) * v 2 = 0 := by
    rw [h0, h1, h2]
    ring
  rw [← hcomb]
  rcases i with ⟨_ | _ | _ | ki, hki⟩
  · simp [matVec, matMul, matId]; ring
  · simp [matVec, matMul, matId]; ring
  · simp [matVec, matMul, matId]; ring
  · omega

private lemma conjMat_det {K : Type*} [CommRing K] (M : Mat3 K) (v : Fin 3 → K) :
    matDet (conjMat M v) = matDet (cyclicBasis M v) := by
  simp [matDet, conjMat, cyclicBasis]
  ring

private lemma conjMat_mul {K : Type*} [CommRing K] (M : Mat3 K)
    (hdet : matDet M = 1) (v : Fin 3 → K) :
    matMul M (conjMat M v) = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) := by
  funext i j
  rcases j with ⟨_ | _ | _ | kj, hkj⟩
  · simp [matMul, conjMat, steinbergSec, matVec]
    ring
  · have hch := cayley_hamilton_vec M v i
    rw [hdet, one_mul] at hch
    have hlhs :
        matMul M (conjMat M v) i 1 =
          matVec M (matVec M (matVec M v)) i - matTr M * matVec M (matVec M v) i := by
      simp [matMul, conjMat, matVec]
      ring
    have hrhs :
        matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) i 1 =
          -(matTr2 M * matVec M v i) + v i := by
      simp [matMul, conjMat, steinbergSec]
      ring
    change matMul M (conjMat M v) i 1 =
      matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) i 1
    rw [hlhs, hrhs]
    calc
      matVec M (matVec M (matVec M v)) i - matTr M * matVec M (matVec M v) i
          = (matVec M (matVec M (matVec M v)) i - matTr M * matVec M (matVec M v) i +
              matTr2 M * matVec M v i - v i) + (-(matTr2 M * matVec M v i) + v i) := by ring
      _ = 0 + (-(matTr2 M * matVec M v i) + v i) := by rw [hch]
      _ = -(matTr2 M * matVec M v i) + v i := zero_add _
  · simp [matMul, conjMat, steinbergSec, matVec]
  · omega

/-! ### Part 3: Popov's characteristic `p > 0` cross-sections -/

private lemma popov_props {K : Type*} [CommRing K] (q : ℕ) (a b : K) :
    matDet (popovMat q a b) = 1 ∧
    adjQuot (popovMat q a b) = (a ^ q, b + a * (a ^ q - a)) ∧
    matDet (cyclicBasis (popovMat q a b) vecE3) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matDet, popovMat]
  · refine Prod.ext ?_ ?_
    · simp [adjQuot, matTr, popovMat]
    · simp [adjQuot, matTr2, popovMat]
      ring
  · simp [matDet, cyclicBasis, matVec, popovMat, vecE3]

private lemma frob_pow_sub {K : Type*} [CommRing K] (p : ℕ)
    (hfrob : ∀ x y : K, (x - y) ^ p = x ^ p - y ^ p) :
    ∀ d : ℕ, ∀ x y : K, (x - y) ^ (p ^ d) = x ^ (p ^ d) - y ^ (p ^ d)
  | 0, x, y => by simp
  | d + 1, x, y => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, frob_pow_sub p hfrob d x y, hfrob]

private lemma frob_pow_surj {K : Type*} [CommRing K] (p : ℕ)
    (hsurj : ∀ y : K, ∃ x : K, x ^ p = y) :
    ∀ d : ℕ, ∀ y : K, ∃ x : K, x ^ (p ^ d) = y
  | 0, y => ⟨y, by simp⟩
  | d + 1, y => by
    rcases hsurj y with ⟨z, hz⟩
    rcases frob_pow_surj p hsurj d z with ⟨x, hx⟩
    exact ⟨x, by rw [pow_succ, pow_mul, hx, hz]⟩

private lemma field_pow_eq_zero {K : Type*} [Field K] :
    ∀ (n : ℕ) {x : K}, x ^ n = 0 → x = 0
  | 0, _, h => absurd h (by simp)
  | n + 1, x, h => by
    rw [pow_succ] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact field_pow_eq_zero n h1
    · exact h2

private lemma popov_bijective {K : Type*} [Field K] (p d : ℕ)
    (hfrob : ∀ x y : K, (x - y) ^ p = x ^ p - y ^ p)
    (hsurj : ∀ y : K, ∃ x : K, x ^ p = y) :
    Function.Bijective (fun ab : K × K => adjQuot (popovMat (p ^ d) ab.1 ab.2)) := by
  constructor
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    dsimp only at h
    have h₁ := (popov_props (p ^ d) a₁ b₁).2.1
    have h₂ := (popov_props (p ^ d) a₂ b₂).2.1
    rw [h₁, h₂] at h
    have ha_pow : a₁ ^ (p ^ d) = a₂ ^ (p ^ d) := congrArg Prod.fst h
    have hb_eq : b₁ + a₁ * (a₁ ^ (p ^ d) - a₁) = b₂ + a₂ * (a₂ ^ (p ^ d) - a₂) :=
      congrArg Prod.snd h
    have hsub : (a₁ - a₂) ^ (p ^ d) = 0 := by
      rw [frob_pow_sub p hfrob d a₁ a₂, ha_pow, sub_self]
    have ha : a₁ = a₂ := sub_eq_zero.mp (field_pow_eq_zero (p ^ d) hsub)
    subst ha
    have hb : b₁ = b₂ := add_right_cancel hb_eq
    subst hb
    rfl
  · rintro ⟨x, y⟩
    rcases frob_pow_surj p hsurj d x with ⟨a, ha⟩
    refine ⟨(a, y - a * (x - a)), ?_⟩
    dsimp only
    rw [(popov_props (p ^ d) a (y - a * (x - a))).2.1, ha]
    refine Prod.ext rfl ?_
    ring

/-! ### Part 4: Inseparability and Jacobian singularity -/

private lemma popov_inseparable {K : Type*} [Field K] (p d : ℕ)
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hp0 : (p : K) = 0) :
    (∀ g : List K, compPowCoeff g (p ^ d) 1 ≠ (1 : K)) ∧
    (∀ a : K, ((p ^ d : ℕ) : K) * a ^ (p ^ d - 1) * (1 : K) - 0 = 0) := by
  have hq : 2 ≤ p ^ d := by
    calc
      2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd
  refine ⟨?_, ?_⟩
  · intro g
    unfold compPowCoeff
    have hmod : 1 % (p ^ d) ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [hmod]
  · intro a
    have hpd0 : ((p ^ d : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, hp0, zero_pow (by omega)]
    rw [hpd0]
    ring

end OMA.P_mo_117552

theorem OMA.solution : type_of% @OMA.S_mo_117552.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ a b
    exact OMA.P_mo_117552.steinberg_props a b
  · intro K _ M
    exact ⟨OMA.P_mo_117552.cayley_hamilton M,
      fun hdet v => ⟨OMA.P_mo_117552.conjMat_det M v,
        OMA.P_mo_117552.conjMat_mul M hdet v⟩⟩
  · intro K _ q a b
    exact OMA.P_mo_117552.popov_props q a b
  · intro K _ p d _ _ hfrob hsurj
    exact OMA.P_mo_117552.popov_bijective p d hfrob hsurj
  · intro K _ p d hp hd hp0
    exact OMA.P_mo_117552.popov_inseparable p d hp hd hp0
