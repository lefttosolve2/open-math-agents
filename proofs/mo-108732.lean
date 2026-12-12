import OMAStatements.S_mo_108732
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open OMA.S_mo_108732
open scoped BigOperators

namespace OMA.P_mo_108732

lemma even_moved {S : Type*} [DecidableEq S] (σ : S → S) (hσ : Function.Involutive σ)
    (s : Finset S) (hs : ∀ i ∈ s, σ i ∈ s ∧ σ i ≠ i) : Even s.card := by
  refine Finset.strongInductionOn
    (p := fun t => (∀ i ∈ t, σ i ∈ t ∧ σ i ≠ i) → Even t.card) s ?_ hs
  intro s ih hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  obtain ⟨hj, hji⟩ := hs i hi
  have hj' : σ i ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
  obtain ⟨k, hk⟩ := ih _ ((Finset.erase_ssubset hj').trans (Finset.erase_ssubset hi)) (by
    intro a ha
    simp only [Finset.mem_erase] at ha ⊢
    obtain ⟨hm, hn⟩ := hs a ha.2.2
    exact ⟨⟨fun e => ha.2.1 (by simpa [hσ a, hσ i] using congrArg σ e),
      fun e => ha.1 (by simpa [hσ a] using congrArg σ e), hm⟩, hn⟩)
  have hcard := Finset.card_pos.mpr ⟨σ i, hj'⟩
  rw [Finset.card_erase_of_mem hi] at hcard
  rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi] at hk
  exact ⟨k + 1, by omega⟩

end OMA.P_mo_108732

open OMA.P_mo_108732

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A L _ _ _ _ _ _ τ ρ hinv hmul hρ
    have htwo : (2 : K) ≠ 0 := by norm_num
    have hc : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ htwo
    let p := (2 : K)⁻¹ • (LinearMap.id + τ)
    let q := (2 : K)⁻¹ • (LinearMap.id - τ)
    have hp (a : A) : τ (p a) = p a := by
      simp [p, hinv, add_comm]
    have hq (a : A) : τ (q a) = -q a := by
      simp only [q, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
        map_sub, hinv, ← smul_neg, neg_sub]
    have hsum (a : A) : p a + q a = a := by
      change (2 : K)⁻¹ • (a + τ a) + (2 : K)⁻¹ • (a - τ a) = a
      rw [← smul_add, show a + τ a + (a - τ a) = (2 : K) • a by
        rw [two_smul]; abel, smul_smul, hc, one_smul]
    have hz (a : A) (ha : τ a = a) (hb : τ a = -a) : a = 0 := by
      have hh : (2 : K) • a = 0 := by
        calc
          (2 : K) • a = τ a + a := by rw [two_smul, ha]
          _ = 0 := by rw [hb, neg_add_cancel]
      simpa [smul_smul, hc] using congrArg ((2 : K)⁻¹ • ·) hh
    refine ⟨?_, ?_, ?_⟩
    · intro x a
      simp [hmul, hρ, sub_eq_add_neg, add_comm]
    · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
      constructor
      · intro a ha hb
        exact hz a (by simpa [LinearMap.mem_ker, sub_eq_zero] using ha)
          (eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hb))
      · apply top_unique
        intro a _
        rw [← hsum a]
        apply Submodule.add_mem_sup
        · simp [LinearMap.mem_ker, hp]
        · simp [LinearMap.mem_ker, hq]
    · intro φ
      refine ⟨(p.comp φ, q.comp φ), ⟨fun x => hp _, fun x => hq _, fun x => (hsum _).symm⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
      have he (x : L) : u x - p (φ x) = 0 := by
        have hdiff : u x - p (φ x) = q (φ x) - v x := by
          have h' : φ x = u x + v x := huv x
          calc
            u x - p (φ x) = (u x + v x) - (p (φ x) + q (φ x)) + (q (φ x) - v x) := by abel
            _ = _ := by rw [← h', hsum, sub_self, zero_add]
        apply hz
        · simp [hu, hp]
        · rw [hdiff]
          simp [hq, hv, neg_sub, sub_eq_add_neg, add_comm]
      apply Prod.ext
      · exact LinearMap.ext fun x => sub_eq_zero.mp (he x)
      · apply LinearMap.ext
        intro x
        have h := hsum (φ x)
        exact add_left_cancel ((congrArg (· + v x) (sub_eq_zero.mp (he x))).symm.trans ((huv x).symm.trans h.symm))
  · intro K S _ _ _ _ σ hσ
    dsimp only
    let M := signedPermMat K σ
    let c := (2 : K)⁻¹
    change M * M = 1 ∧ _
    have hM : M * M = 1 := by
      ext i j
      simp only [Matrix.mul_apply]
      change (∑ k, (if k = σ i then (-1 : K) else 0) *
        (if j = σ k then -1 else 0)) = _
      rw [Finset.sum_eq_single (σ i)]
      · simp [hσ, Matrix.one_apply, eq_comm]
      · intro k _ hk
        simp [hk]
      · simp
    have hc : c + c = 1 := by dsimp [c]; field_simp; ring
    have hcc : c * c * (2 : K) = c := by dsimp [c]; field_simp
    have ha : (1 - M) * (1 - M) = (2 : K) • (1 - M) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hM, two_smul]
      abel
    have hb : (1 + M) * (1 + M) = (2 : K) • (1 + M) := by
      simp only [add_mul, mul_add, one_mul, mul_one, hM, two_smul]
      abel
    have hab : (1 - M) * (1 + M) = 0 := by simp [sub_mul, mul_add, hM]
    have hba : (1 + M) * (1 - M) = 0 := by simp [add_mul, mul_sub, hM, add_comm]
    let f := (Finset.univ.filter fun i => σ i = i).card
    let m := (Finset.univ.filter fun i => σ i ≠ i).card
    have he : Even m := even_moved σ hσ _ (by
      intro i hi
      have h : σ i ≠ i := (Finset.mem_filter.mp hi).2
      exact ⟨by simp [hσ, Ne.symm h], h⟩)
    have ht : f + m = Fintype.card S := Finset.card_filter_add_card_filter_not _
    have hm : m / 2 + m / 2 = m := by obtain ⟨k, hk⟩ := he; omega
    have htr : M.trace = -(f : K) := by
      unfold M Matrix.trace
      change (∑ i, if i = σ i then (-1 : K) else 0) = _
      unfold f
      rw [Finset.natCast_card_filter, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : σ i = i
      · simp [h]
      · simp [h, Ne.symm h]
    have hcast : (m : K) = (m / 2 : ℕ) + ((m / 2 : ℕ) : K) := by exact_mod_cast hm.symm
    have htotal : (Fintype.card S : K) = (f : K) + (m : K) := by exact_mod_cast ht.symm
    refine ⟨hM, ?_, ?_, ?_, ?_, ?_, he, ?_, ?_, by omega, ?_, ?_⟩
    · change (c • (1 - M)) * (c • (1 - M)) = c • (1 - M)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha, smul_smul, hcc]
    · change (c • (1 + M)) * (c • (1 + M)) = c • (1 + M)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hb, smul_smul, hcc]
    · change (c • (1 - M)) * (c • (1 + M)) = 0
      rw [smul_mul_assoc, mul_smul_comm, hab, smul_zero, smul_zero]
    · change (c • (1 + M)) * (c • (1 - M)) = 0
      rw [smul_mul_assoc, mul_smul_comm, hba, smul_zero, smul_zero]
    · change c • (1 - M) + c • (1 + M) = 1
      rw [← smul_add, show (1 - M) + (1 + M) = (1 : Matrix S S K) + 1 by abel,
        smul_add, ← add_smul, hc, one_smul]
    · change (c • (1 - M)).trace = ((f + m / 2 : ℕ) : K)
      simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr, htotal, hcast,
        Nat.cast_add, smul_eq_mul]
      linear_combination ((f : K) + ((m / 2 : ℕ) : K)) * hc
    · change (c • (1 + M)).trace = ((m / 2 : ℕ) : K)
      simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htr, htotal, hcast,
        smul_eq_mul]
      linear_combination ((m / 2 : ℕ) : K) * hc
    · change c • (1 + M) = 0 ↔ _
      constructor
      · intro h i
        have hh := congrArg (fun a : Matrix S S K => a i (σ i)) h
        by_contra hn
        have hn' : i ≠ σ i := Ne.symm hn
        simp [M, signedPermMat, Matrix.one_apply, hn', c] at hh
      · intro h
        ext i j
        by_cases hij : i = j
        · subst j
          simp [M, signedPermMat, Matrix.one_apply, h]
        · simp [M, signedPermMat, Matrix.one_apply, h, hij, Ne.symm hij]
    · change m / 2 = 0 ↔ _
      have hh : m = 0 ↔ ∀ i, σ i = i := by
        simp [m, Finset.filter_eq_empty_iff]
      rw [← hh]
      omega
  · intro K _ _ n hn
    have hnK : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X Y Z
      have hj (U V : Matrix (Fin n) (Fin n) K) : (slJordan U V).trace = 0 := by
        simp [slJordan, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, Matrix.trace_mul_comm V U]
        field_simp
        ring
      have hcyc (U V W : Matrix (Fin n) (Fin n) K) :
          (U * V * W).trace = (V * W * U).trace := by
        rw [Matrix.mul_assoc U V W, Matrix.trace_mul_comm U (V * W)]
      have hd : (slBracket Z X * Y).trace + (X * slBracket Z Y).trace = 0 := by
        simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
        rw [hcyc Z X Y]
        ring
      refine ⟨?_, hj X Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [isTraceless, slBracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
      · unfold slBracket
        abel
      · simp [slJordan, add_comm, Matrix.trace_mul_comm Y X]
      · unfold slBracket
        noncomm_ring
      · simp only [slBracket, slJordan, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm,
          smul_mul_assoc, mul_one, one_mul, Matrix.trace_sub, ← Matrix.mul_assoc] at hd ⊢
        have hsum := congrArg (fun a : K => (2 / (n : K)) • a • (1 : Matrix (Fin n) (Fin n) K)) hd
        simp only [add_smul, smul_add, zero_smul, smul_zero] at hsum
        rw [sub_add_sub_comm, hsum, sub_zero]
        noncomm_ring
      · simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
        rw [hcyc Y X Z, hcyc X Y Z]
        ring
      · intro hY hZ
        simp only [isTraceless] at hY hZ
        simp only [slJordan, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
          hY, hZ, smul_zero, sub_zero, ← Matrix.mul_assoc]
        rw [hcyc X Y Z]
        abel
    · let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
      refine ⟨Matrix.single i j 1, Matrix.single j i 1, ?_, ?_, ?_⟩
      · exact Matrix.trace_single_eq_of_ne i j (1 : K) hij
      · exact Matrix.trace_single_eq_of_ne j i (1 : K) hij.symm
      · intro h
        have hh := congrArg (fun a : Matrix (Fin n) (Fin n) K => a i i) h
        simp [slBracket, Matrix.single_apply, hij.symm] at hh
    · intro X Y hX hY
      simp only [isTraceless, Matrix.trace_fin_two] at hX hY
      have hx : X 1 1 = -X 0 0 := by linear_combination hX
      have hy : Y 1 1 = -Y 0 0 := by linear_combination hY
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slJordan, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply, hx, hy] <;> ring
    · intro hn3
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      let k : Fin n := ⟨2, by omega⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
      have hik : i ≠ k := by intro h; have := congrArg Fin.val h; contradiction
      have hjk : j ≠ k := by
        intro h
        have e := congrArg Fin.val h
        change 1 = 2 at e
        omega
      let X : Matrix (Fin n) (Fin n) K := Matrix.single i j 1 + Matrix.single j i 1
      have hX : X * X = Matrix.single i i 1 + Matrix.single j j 1 := by
        simp [X, add_mul, mul_add, hij, hij.symm, add_comm]
      refine ⟨X, ?_, ?_⟩
      · simp [isTraceless, X, Matrix.trace_add, Matrix.trace_single_eq_of_ne, hij, hij.symm]
      · intro h
        have hh := congrArg (fun a : Matrix (Fin n) (Fin n) K => a k k) h
        norm_num [slJordan, hX, Matrix.trace_add, Matrix.single_apply, hik, hjk,
          Matrix.one_apply, div_eq_mul_inv, hnK] at hh
