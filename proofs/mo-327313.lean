import OMAStatements.S_mo_327313
import Mathlib

-- Credit: @pankajarm

namespace OMA.X327

open OMA.S_mo_327313

theorem dtA {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (n : ℕ) (h : n < 9 * g - 9)
    (hn : n % 3 = 0) (hk : n / 3 < 3 * g - 3) :
    dtIntersect P x ⟨n, h⟩ = x.m ⟨n / 3, hk⟩ := by
  simp only [dtIntersect, hn]

theorem dtB {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (n : ℕ) (h : n < 9 * g - 9)
    (hn : n % 3 = 1) (hk : n / 3 < 3 * g - 3) :
    dtIntersect P x ⟨n, h⟩ = dualCoeff P ⟨n / 3, hk⟩ * (x.t ⟨n / 3, hk⟩).natAbs
      + returnOffset P x.m ⟨n / 3, hk⟩ := by
  simp only [dtIntersect, hn]

theorem dtC {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (n : ℕ) (h : n < 9 * g - 9)
    (hn : n % 3 = 2) (hk : n / 3 < 3 * g - 3) :
    dtIntersect P x ⟨n, h⟩ = dualCoeff P ⟨n / 3, hk⟩ * (x.t ⟨n / 3, hk⟩ - (x.m ⟨n / 3, hk⟩ : ℤ)).natAbs
      + returnOffset P x.m ⟨n / 3, hk⟩ := by
  simp only [dtIntersect, hn]

theorem dt0 {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3))
    (h : 3 * k.1 < 9 * g - 9) : dtIntersect P x ⟨3 * k.1, h⟩ = x.m k := by
  rw [dtA P x _ h (by omega) (by omega)]
  congr 1; ext; simp

theorem dt1 {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3))
    (h : 3 * k.1 + 1 < 9 * g - 9) : dtIntersect P x ⟨3 * k.1 + 1, h⟩ =
      dualCoeff P k * (x.t k).natAbs + returnOffset P x.m k := by
  rw [dtB P x _ h (by omega) (by omega)]
  have : (⟨(3 * k.1 + 1) / 3, by omega⟩ : Fin (3 * g - 3)) = k := by ext; simp; omega
  rw [this]

theorem dt2 {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3))
    (h : 3 * k.1 + 2 < 9 * g - 9) : dtIntersect P x ⟨3 * k.1 + 2, h⟩ =
      dualCoeff P k * (x.t k - (x.m k : ℤ)).natAbs + returnOffset P x.m k := by
  rw [dtC P x _ h (by omega) (by omega)]
  have : (⟨(3 * k.1 + 2) / 3, by omega⟩ : Fin (3 * g - 3)) = k := by ext; simp; omega
  rw [this]

theorem dualCoeff_pos {g : ℕ} (P : PantsDecomp g) (k : Fin (3 * g - 3)) : 1 ≤ dualCoeff P k := by
  unfold dualCoeff; split_ifs <;> omega

theorem dt_ext {g : ℕ} {P : PantsDecomp g} (x y : DTCurve P) (hm : x.m = y.m) (ht : x.t = y.t) :
    x = y := by
  cases x; cases y; simp only at hm ht; subst hm ht; rfl

def pantsEx (g : ℕ) (hg : 2 ≤ g) : PantsDecomp g where
  cuff p i := ⟨(3 * p.1 + i.1) / 2, by omega⟩
  adj k := ((⟨2 * k.1 / 3, by omega⟩, ⟨2 * k.1 % 3, by omega⟩),
    (⟨(2 * k.1 + 1) / 3, by omega⟩, ⟨(2 * k.1 + 1) % 3, by omega⟩))
  adj_ne k := by
    intro h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    omega
  adj_cuff_fst k := by ext; simp only; omega
  adj_cuff_snd k := by ext; simp only; omega
  cuff_mem_adj p i := by
    have hp := p.2
    have hi := i.2
    rcases Nat.even_or_odd (3 * p.1 + i.1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      ext <;> simp only <;> omega
    · right
      ext <;> simp only <;> omega

theorem part1 : ∀ g : ℕ, 2 ≤ g → Nonempty (PantsDecomp g) :=
  fun g hg => ⟨pantsEx g hg⟩

theorem part2 : ∀ (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g),
      Function.Injective (fun x : DTCurve P => fun idx : Fin (9 * g - 9) =>
        dtIntersect P x idx) := by
  intro g hg P x y hxy
  have H : ∀ idx, dtIntersect P x idx = dtIntersect P y idx := fun idx => congrFun hxy idx
  have hm : x.m = y.m := by
    funext k
    have := H ⟨3 * k.1, by omega⟩
    rwa [dt0, dt0] at this
  apply dt_ext x y hm
  funext k
  have h1 := H ⟨3 * k.1 + 1, by omega⟩
  have h2 := H ⟨3 * k.1 + 2, by omega⟩
  rw [dt1, dt1, hm] at h1
  rw [dt2, dt2, hm] at h2
  have hd := dualCoeff_pos P k
  have e1 : (x.t k).natAbs = (y.t k).natAbs := by
    have := Nat.add_right_cancel h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have e2 : (x.t k - (y.m k : ℤ)).natAbs = (y.t k - (y.m k : ℤ)).natAbs := by
    have := Nat.add_right_cancel h2
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have n1 := x.twist_nonneg k
  have n2 := y.twist_nonneg k
  rw [hm] at n1
  rcases Int.natAbs_eq_natAbs_iff.mp e1 with a | a <;>
  rcases Int.natAbs_eq_natAbs_iff.mp e2 with b | b
  all_goals
    rcases Nat.eq_zero_or_pos (y.m k) with c | c
    · have := n1 c; have := n2 c; simp only [c, Nat.cast_zero] at a b; omega
    · omega

theorem part3 : ∀ (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3)),
      dtIntersect P x ⟨3 * k.1 + 2, by omega⟩ =
        dtIntersect P (dehnTwistInv P k x) ⟨3 * k.1 + 1, by omega⟩ ∧
      ∀ j : Fin (3 * g - 3),
        dtIntersect P (dehnTwist P k x) ⟨3 * j.1, by omega⟩ =
          dtIntersect P x ⟨3 * j.1, by omega⟩ := by
  intro g hg P x k
  refine ⟨?_, ?_⟩
  · rw [dt2, dt1]
    simp [dehnTwistInv]
  · intro j
    rw [dt0, dt0]
    rfl

def curveA {g : ℕ} (P : PantsDecomp g) (c : ℕ) (k0 : Fin (3 * g - 3)) (s : ℤ) (hs : 0 ≤ s) :
    DTCurve P where
  m := fun _ => 2 * c
  t := fun j => if j = k0 then s else 0
  twist_nonneg := fun j _ => by split_ifs <;> omega
  pants_even := fun p => ⟨3 * c, by ring⟩

def curveB {g : ℕ} (P : PantsDecomp g) (k0 : Fin (3 * g - 3)) : DTCurve P where
  m := fun _ => 2
  t := fun j => if j = k0 then -1 else 0
  twist_nonneg := fun j hj => by simp at hj
  pants_even := fun p => ⟨3, by ring⟩

theorem part4 : ∀ (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g),
      ¬ Function.Injective (fun x : DTCurve P => fun k : Fin (3 * g - 3) =>
          dtIntersect P x ⟨3 * k.1, by omega⟩) ∧
      ¬ Function.Injective (fun x : DTCurve P => fun idx : Fin (6 * g - 6) =>
          dtIntersect P x ⟨3 * (idx.1 / 2) + idx.1 % 2, by omega⟩) := by
  intro g hg P
  let k0 : Fin (3 * g - 3) := ⟨0, by omega⟩
  refine ⟨?_, ?_⟩
  · intro hinj
    have := @hinj (curveA P 0 k0 0 le_rfl) (curveA P 0 k0 1 (by norm_num)) (by
      funext k
      simp only [dt0]
      rfl)
    have := congrFun (congrArg DTCurve.t this) k0
    simp [curveA] at this
  · intro hinj
    have := @hinj (curveA P 1 k0 1 (by norm_num)) (curveB P k0) (by
      funext idx
      have hi := idx.2
      show dtIntersect P _ ⟨3 * (idx.1 / 2) + idx.1 % 2, _⟩ = dtIntersect P _ ⟨3 * (idx.1 / 2) + idx.1 % 2, _⟩
      rcases Nat.mod_two_eq_zero_or_one idx.1 with r | r
      · rw [dtA P _ _ (by omega) (by omega) (by omega), dtA P _ _ (by omega) (by omega) (by omega)]
        rfl
      · rw [dtB P _ _ (by omega) (by omega) (by omega), dtB P _ _ (by omega) (by omega) (by omega)]
        have hm : (curveA P 1 k0 1 (by norm_num)).m = (curveB P k0).m := rfl
        rw [hm]
        congr 2
        simp only [curveA, curveB]
        split_ifs <;> rfl)
    have := congrFun (congrArg DTCurve.t this) k0
    simp [curveA, curveB] at this

end OMA.X327

theorem OMA.solution : type_of% @OMA.S_mo_327313.main :=
  ⟨OMA.X327.part1, OMA.X327.part2, OMA.X327.part3, OMA.X327.part4⟩
