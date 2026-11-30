import FormalConjectures.ErdosProblems.«709»
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Genbox's merged digit construction (PR #2168), followed by a direct binary-log estimate. -/

open Finset Filter Asymptotics
open Erdos709

namespace DistinctWindow

-- The slope encodes the entire word. The intercept makes digit j disappear at time j.
abbrev Word (k : ℕ) := Fin (k+1) → Fin (k+2)

def slope {k : ℕ} (v : Word k) : ℕ := finFunctionFinEquiv v

def weight {k : ℕ} (v : Word k) : ℕ :=
  ∑ i : Fin (k+1), i.val * (v i).val * (k+2)^i.val

private theorem slope_inj (k : ℕ) : Function.Injective (@slope k) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

private theorem cancel_digit {k : ℕ} (j : Fin (k+1)) (v w : Word k)
    (h : v ∘ j.succAbove = w ∘ j.succAbove) :
    j.val * slope v + weight w = j.val * slope w + weight v := by
  unfold slope weight
  simp_rw [finFunctionFinEquiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = j
  · subst i
    ring
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq he
    have e : v (j.succAbove l) = w (j.succAbove l) := congrFun h l
    rw [e]

private theorem layer {a r start M k y : ℕ} (hr : 0 < r) (hra : r ≤ a)
    (hM : M ≤ a) (h0 : a ∣ start+r) (hy : a ∣ y)
    (hylo : start < y) (hyhi : y ≤ start+(k+1)*M) :
    ∃ j : Fin (k+1), y = start+r+j.val*a := by
  have hlo : start+r ≤ y := by
    by_contra! h
    have hdiv := Nat.dvd_sub h0 hy
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdiv
    omega
  obtain ⟨j, hj⟩ := Nat.dvd_sub hy h0
  have eqy : y = start+r+j*a := by rw [mul_comm] at hj; omega
  refine ⟨⟨j, ?_⟩, eqy⟩
  by_contra! h
  have := Nat.mul_le_mul h hM
  omega

private theorem adm_nonempty (n : ℕ) : ({c : ℝ | IsAdmissible n c}).Nonempty := by
  classical
  refine ⟨(n : ℝ), ?_⟩
  intro A hcard ha start len hlen
  let M := A.sup id
  let ix : A ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
  have hlen' : n * M ≤ len := by exact_mod_cast hlen
  have hslot (a : A) : ∃ y ∈ window (start+(ix a).val*M) M, a.val ∣ y :=
    exists_multiple_in_window _ _ _ (by have := ha a.val a.prop; omega)
      (Finset.le_sup (f := id) a.prop)
  choose g hg hd using hslot
  refine ⟨fun x => if hx : x ∈ A then g ⟨x,hx⟩ else 0, ?_, ?_⟩
  · intro x hx y hy he
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [dif_pos hx, dif_pos hy] at he
    let a : A := ⟨x,hx⟩
    let b : A := ⟨y,hy⟩
    have ga := hg a
    have gb := hg b
    simp only [window, mem_Icc] at ga gb
    have eqg : g a = g b := he
    have step (i j : ℕ) (h : i < j) : i*M+M ≤ j*M := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    have eqix : (ix a).val = (ix b).val := by
      rcases lt_trichotomy (ix a).val (ix b).val with h|h|h
      · have := step _ _ h; omega
      · exact h
      · have := step _ _ h; omega
    exact congrArg Subtype.val (ix.injective (Fin.ext eqix))
  · intro x hx
    simp only [dif_pos hx]
    let a : A := ⟨x,hx⟩
    refine ⟨?_, hd a⟩
    have z := hg a
    simp only [window, mem_Icc] at z ⊢
    have l := Nat.mul_le_mul_right M (Nat.succ_le_of_lt (ix a).isLt)
    rw [Nat.succ_mul] at l
    change start+1 ≤ g a ∧ g a ≤ start+len
    omega
-- Each layer has at most (k+2)^k values because one coordinate is invisible.
private theorem obstruction (n k : ℕ) (hn : (k+2)^(k+1) ≤ n) :
    ((k+1 : ℕ) : ℝ) / 2 ≤ f n := by
  classical
  let B := (k+2)^(k+1)
  let D := B.factorial
  let W := Finset.univ.sup (@weight k)
  let T := n+B+W+1
  let M := T*D+1
  let a (v : Word k) := (T+slope v)*D+1
  let r (v : Word k) := (W-weight v)*D+1
  have hD : 0 < D := Nat.factorial_pos _
  have hs (v : Word k) : slope v < B := (finFunctionFinEquiv v).isLt
  have hw (v : Word k) : weight v ≤ W := Finset.le_sup (by simp)
  have haeq (v : Word k) : a v = M+slope v*D := by dsimp [a,M]; ring
  have hM (v : Word k) : M ≤ a v := by rw [haeq]; omega
  have hr (v : Word k) : r v ≤ a v := by
    apply le_trans _ (hM v)
    exact Nat.succ_le_succ (Nat.mul_le_mul_right D (by dsimp [T]; omega))
  have hainj : Function.Injective a := by
    intro v w e
    rw [haeq,haeq] at e
    apply slope_inj k
    exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel e)
  have cp (v w : Word k) (h : slope v < slope w) : (a v).Coprime (a w) := by
    apply Nat.coprime_mul_succ
    rw [Nat.add_sub_add_left]
    exact Nat.dvd_factorial (by omega) (by have := hs w; omega)
  have pair : Set.Pairwise (↑(Finset.univ : Finset (Word k))) (fun v w => (a v).Coprime (a w)) := by
    intro v _ w _ h
    rcases lt_or_gt_of_ne (fun e => h (slope_inj k e)) with hl|hl
    · exact cp _ _ hl
    · exact (cp _ _ hl).symm
  let crt := Nat.chineseRemainderOfFinset (fun v => a v-r v) a univ
    (fun _ _ => Nat.succ_ne_zero _) pair
  let start := crt.val
  have hd (v : Word k) : a v ∣ start+r v := by
    apply Nat.modEq_zero_iff_dvd.mp
    have z := (crt.prop v (mem_univ v)).add_right (r v)
    rw [Nat.sub_add_cancel (hr v)] at z
    exact z.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have hT : n+1 ≤ M := by
    have ht : T ≤ T*D := Nat.le_mul_of_pos_right _ hD
    dsimp [M,T] at *
    omega
  have hTpos : 2 ≤ M := by
    have hn1 : 0 < n := lt_of_lt_of_le (pow_pos (by omega) _) hn
    omega
  let U := Finset.Icc 2 (2*M)
  let S := Finset.univ.image a
  have hS : S ⊆ U := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_Icc.mpr ⟨hTpos.trans (hM v), ?_⟩
    have hst : slope v ≤ T := by have := hs v; dsimp [T]; omega
    have := Nat.mul_le_mul_right D hst
    rw [haeq]
    dsimp [M] at *
    omega
  have hSc : S.card = B := by simp [S,Finset.card_image_of_injective _ hainj,B,Word]
  obtain ⟨A,hSA,hAU,hAc⟩ := Finset.exists_subsuperset_card_eq hS (n := n)
    (hSc ▸ hn) (by simp [U,Nat.card_Icc]; omega)
  have hAa (v : Word k) : a v ∈ A := hSA (Finset.mem_image_of_mem _ (mem_univ v))
  have hAn (x) (hx : x ∈ A) : 2 ≤ x := (Finset.mem_Icc.mp (hAU hx)).1
  have hsup : A.sup id ≤ 2*M := Finset.sup_le fun x hx => (Finset.mem_Icc.mp (hAU hx)).2
  apply le_csInf (adm_nonempty n)
  intro c hc
  by_contra! small
  have hc' : IsAdmissible n c := hc
  have len : c * ((A.sup id : ℕ) : ℝ) ≤ (((k+1)*M : ℕ) : ℝ) := by
    have hl := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (A.sup id) : (0 : ℝ) ≤ _)
    have hs' : ((A.sup id : ℕ) : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast hsup
    have hz := mul_le_mul_of_nonneg_left hs' (by positivity : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ)/2)
    push_cast at *
    nlinarith
  obtain ⟨g,hginj,hg⟩ := hc' A hAc hAn start ((k+1)*M) len
  have layers (v : Word k) :
      ∃ j : Fin (k+1), g (a v) = start+r v+j.val*a v := by
    obtain ⟨hy,hdiv⟩ := hg (a v) (hAa v)
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hy
    exact layer (Nat.succ_pos _) (hr v) (hM v) (hd v) hdiv (by omega) hu
  choose J hJ using layers
  let key (v : Word k) : Fin (k+1) × (Fin k → Fin (k+2)) := (J v, v ∘ (J v).succAbove)
  have inj : Function.Injective key := by
    intro v w e
    have ej : J v = J w := congrArg Prod.fst e
    have ev : v ∘ (J v).succAbove = w ∘ (J w).succAbove := congrArg Prod.snd e
    rw [← ej] at ev
    have hcancel := cancel_digit (J v) v w ev
    have hwv := Nat.sub_add_cancel (hw v)
    have hww := Nat.sub_add_cancel (hw w)
    have hsum : W-weight v+(J v).val*slope v = W-weight w+(J v).val*slope w := by omega
    have hmul := congrArg (· * D) hsum
    apply hainj
    apply hginj (hAa v) (hAa w)
    rw [hJ v,hJ w,← ej,haeq,haeq]
    dsimp only [r]
    nlinarith
  have h := Fintype.card_le_of_injective key inj
  simp [Word] at h
  rw [pow_succ] at h
  have hpos : 0 < (k+2)^k := pow_pos (by omega) _
  nlinarith
/-- A square root of the binary logarithm fits the digit construction directly:
the alphabet of a word of length `t` has at most `2^t` letters. -/
theorem weaker : ∃ c > (0 : ℝ), (fun n : ℕ => Real.log n ^ c) =O[atTop] f := by
  refine ⟨1/2, by norm_num, Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  let t := (Nat.log 2 n).sqrt
  have ht : 1 ≤ t := by
    apply Nat.sqrt_pos.mpr
    exact Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hbase : ∀ k : ℕ, k + 1 ≤ 2^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hlo : (t+1)^t ≤ n := by
    calc
      _ ≤ (2^t)^t := Nat.pow_le_pow_left (hbase t) _
      _ = 2^(t^2) := by rw [← pow_mul, pow_two]
      _ ≤ n := Nat.pow_le_of_le_log (by omega) (Nat.sqrt_le' (Nat.log 2 n))
  have hbound := obstruction n (t-1) (by rwa [show t-1+1 = t by omega, show t-1+2 = t+1 by omega])
  rw [show t-1+1 = t by omega] at hbound
  have hu : n < 2^((t+1)^2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt' _))
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_lt_log hnp (show (n:ℝ) < (2:ℝ)^((t+1)^2) by exact_mod_cast hu)
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : Real.sqrt (Real.log n) ≤ (t:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hlog.le.trans ?_⟩
    push_cast
    simpa using mul_le_mul_of_nonneg_left hlog2 (sq_nonneg ((t:ℝ)+1))
  have htr : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hf : 0 ≤ f n := by linarith
  change ‖Real.log n ^ (1/2:ℝ)‖ ≤ 4*‖f n‖
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hf]
  linarith

end DistinctWindow

theorem OMA.solution : type_of% @Erdos709.erdos_709.variants.ersu_lower := DistinctWindow.weaker
