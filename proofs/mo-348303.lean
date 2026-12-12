-- Upstream: statements/mo-348303.lean (declaration OMA.S_mo_348303.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_348303
import Mathlib

namespace OMA.S_mo_348303

theorem sb_fs : ∀ {n : Nat} (f : Fin n → Int), finSumInt f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | n + 1, f => by rw [finSumInt, sb_fs, Fin.sum_univ_castSucc]

theorem sb_fd : ∀ {n : Nat} (u v : Fin n → Int), finDotInt u v = ∑ i, u i * v i
  | 0, _, _ => by simp [finDotInt]
  | n + 1, u, v => by rw [finDotInt, sb_fd, Fin.sum_univ_castSucc]

theorem sb_q8sq : ∀ y : Fin 8, q8Mul y y = 0 → y = 0 ∨ y = 2 := by decide

theorem sb_q8id : ∀ y : Fin 8, q8Mul y y = y → y = 0 := by decide

theorem sb_noiso (φ : Fin 8 → Fin 8) (h : ∀ x y, φ (d4Mul x y) = q8Mul (φ x) (φ y))
    (hs : ∀ y, ∃ x, φ x = y) : False := by
  have hinj : Function.Injective φ := Finite.injective_iff_surjective.mpr hs
  have h0 : φ 0 = 0 := sb_q8id _ (by rw [← h]; rfl)
  have hx : ∀ x : Fin 8, d4Mul x x = 0 → φ x = 0 ∨ φ x = 2 := fun x hx =>
    sb_q8sq _ (by rw [← h, hx, h0])
  rcases hx 4 rfl with a | a <;> rcases hx 5 rfl with b | b <;> rcases hx 6 rfl with c | c
  all_goals first
    | exact absurd (hinj (a.trans b.symm)) (by decide)
    | exact absurd (hinj (a.trans c.symm)) (by decide)
    | exact absurd (hinj (b.trans c.symm)) (by decide)

theorem sb_nn {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) (i : Fin n) (hi : 0 < f i) :
    0 < finSumInt f := by
  rw [sb_fs]; exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

theorem sb_coeff_nn (k : Nat) (t : Int) : 0 ≤ sl2ResCoeff k t := by unfold sl2ResCoeff; split_ifs <;> omega

theorem sb_main : type_of% @main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    sb_noiso, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r m A v w
    simp only [sb_fd, matInd, matRes, sb_fs, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro r m A
    constructor
    · intro H j
      by_contra hc; push Not at hc
      apply H (fun j' => if j' = j then 1 else 0) ⟨j, by simp⟩
      funext i
      simp only [matInd, sb_fs]
      rw [Finset.sum_eq_single j]
      · have := hc i; simp; omega
      · intro b _ hb; simp [hb]
      · simp
    · rintro H w ⟨j, hj⟩ he
      obtain ⟨i, hi⟩ := H j
      have := congrFun he i
      simp only [matInd] at this
      have hpos := sb_nn (fun j' => ((A j' i : Nat) : Int) * ((w j' : Nat) : Int)) (fun _ => by positivity) j
        (by have : (0 : Int) < A j i := by exact_mod_cast hi
            have : (0 : Int) < w j := by exact_mod_cast hj
            positivity)
      omega
  · intro N M f g _ _
    simp only [sl2Dot, torusDot, sl2Ind, sl2Res, sb_fs, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rintro M g ⟨t, ht, hg⟩ he
    have := congrFun he t.natAbs
    simp only [sl2Ind] at this
    have hi : (t + M).toNat < 2 * M + 1 := by omega
    have hpos := sb_nn (fun t' : Fin (2 * M + 1) => ((g ((t'.val : Int) - M) : Nat) : Int) * sl2ResCoeff t.natAbs ((t'.val : Int) - M))
      (fun _ => mul_nonneg (by positivity) (sb_coeff_nn _ _)) ⟨_, hi⟩ (by
        have e : (((t + M).toNat : Nat) : Int) - M = t := by omega
        simp only [e]
        have : sl2ResCoeff t.natAbs t = 1 := by unfold sl2ResCoeff; simp
        rw [this]; exact_mod_cast (by simpa using hg))
    omega
  · intro M m hm hmM
    funext k
    simp only [sl2Ind, sb_fs]
    let h : Fin (2 * M + 1) → Int := fun t => (if (t.val : Int) - M = m then 1 else if (t.val : Int) - M = -m then -1 else 0) * sl2ResCoeff k ((t.val : Int) - M)
    have hodd : ∀ t, h (Fin.rev t) = - h t := by
      intro t
      have e : ((Fin.rev t).val : Int) - M = -((t.val : Int) - M) := by
        rw [Fin.val_rev]; have := t.isLt; omega
      simp only [h, e]
      have ec : sl2ResCoeff k (-((t.val : Int) - M)) = sl2ResCoeff k ((t.val : Int) - M) := by
        unfold sl2ResCoeff; rw [Int.natAbs_neg]
      rw [ec]
      split_ifs <;> omega
    have hs : ∑ t, h t = - ∑ t, h t := by
      rw [← Finset.sum_neg_distrib]
      exact (Equiv.sum_comp Fin.revPerm h).symm.trans (Finset.sum_congr rfl fun t _ => hodd t)
    show ∑ t, h t = 0
    omega
  · intro φ hφ
    have := hφ 1
    simp [pgl2Dim, sl2Dim] at this
    omega
  · intro M
    funext m
    simp only [pgl2IndViaSL2Torus, sb_fs]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h1
    · rw [h1]; unfold sl2ResCoeff; split_ifs with h2
      · omega
      · simp
    · simp
  · rintro M g ⟨t, ht, hg⟩ he
    have := congrFun he t.natAbs
    simp only [pgl2IndViaPGL2Torus] at this
    have hi : (t + M).toNat < 2 * M + 1 := by omega
    have hpos := sb_nn (fun t' : Fin (2 * M + 1) => ((g ((t'.val : Int) - M) : Nat) : Int) * sl2ResCoeff (2 * t.natAbs) (2 * ((t'.val : Int) - M)))
      (fun _ => mul_nonneg (by positivity) (sb_coeff_nn _ _)) ⟨_, hi⟩ (by
        have e : (((t + M).toNat : Nat) : Int) - M = t := by omega
        simp only [e]
        have : sl2ResCoeff (2 * t.natAbs) (2 * t) = 1 := by
          unfold sl2ResCoeff; rw [if_pos]; constructor <;> omega
        rw [this]; exact_mod_cast (by simpa using hg))
    omega

end OMA.S_mo_348303

theorem OMA.solution : type_of% @OMA.S_mo_348303.main := OMA.S_mo_348303.sb_main
