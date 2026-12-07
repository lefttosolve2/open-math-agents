import FormalConjectures.GreensOpenProblems.«40»
import Mathlib

open Green40 Finset
open scoped ENNReal Pointwise

namespace OMA.G40

private def st {M H : Type*} [Fintype M] [AddCommMonoid H] [Module (ZMod 2) H] (l : M → H) (w : M → ZMod 2) : H :=
  ∑ i, w i • l i

private lemma st_fl2 {M H : Type*} [Fintype M] [DecidableEq M] [AddCommMonoid H] [Module (ZMod 2) H]
    (l : M → H) (x : M → ZMod 2) (i j : M) :
    st l (x + ((Pi.single i (1 : ZMod 2) : M → ZMod 2) + (Pi.single j (1 : ZMod 2) : M → ZMod 2))) = st l x + l i + l j := by
  have sa (w w' : M → ZMod 2) : st l (w + w') = st l w + st l w' := by simp only [st, Pi.add_apply, add_smul, sum_add_distrib]
  have ss (k : M) : st l (Pi.single k (1 : ZMod 2) : M → ZMod 2) = l k := by
    unfold st; rw [sum_eq_single k]
    · rw [Pi.single_eq_same, one_smul]
    · intro m _ hm; rw [Pi.single_eq_of_ne hm, zero_smul]
    · exact fun h => absurd (mem_univ k) h
  rw [sa, sa, ss, ss, add_assoc]

private lemma norm2 {M : Type*} [Fintype M] [DecidableEq M] (i j : M) :
    hammingNorm ((Pi.single i (1 : ZMod 2) : M → ZMod 2) + (Pi.single j (1 : ZMod 2) : M → ZMod 2)) ≤ 2 := by
  refine (card_le_card fun l hl => ?_).trans (card_le_two (a := i) (b := j))
  rw [mem_filter] at hl; rw [mem_insert, mem_singleton]; by_contra h; push Not at h
  exact hl.2 (by rw [Pi.add_apply, Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2, add_zero])

private def mlen (k : ℕ) : ℕ := 2 ^ (2 * k + 1) + (2 ^ (2 * k + 1) + (2 ^ k + 2 ^ (k + 1)))

private lemma ex_code (k : ℕ) :
    ∃ V : Finset (𝔽₂ (mlen k + (4 * k + 3))), V.card ≤ 2 ^ mlen k ∧ IsCoveringFinset (mlen k + (4 * k + 3)) 2 V := by
  classical
  let F := GaloisField 2 (2 * k + 1)
  let K1 := Fin k → ZMod 2; let K2 := Fin (k + 1) → ZMod 2
  let M := F ⊕ F ⊕ K1 ⊕ K2
  have : Fintype F := Fintype.ofFinite _
  have hF : Fintype.card F = 2 ^ (2 * k + 1) := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (2 * k + 1) (by omega)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hinj : ∀ x y : F, x ^ 3 = y ^ 3 → x = y := by
    have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2k : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul, mul_comm]; norm_num
    obtain ⟨r, hr⟩ : ∃ r, Fintype.card F - 1 = 3 * r + 1 := by rw [hF, h2k]; generalize 4 ^ k = w at h4; exact ⟨(2 * w - 2) / 3, by omega⟩
    have key (z : F) (hz : z ^ 3 = 1) : z = 1 := by
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      have h1 := FiniteField.pow_card_sub_one_eq_one z hz0
      rwa [hr, pow_succ, pow_mul, hz, one_pow, one_mul] at h1
    intro x y h; by_cases hy : y = 0
    · subst hy; simpa using h
    · exact (div_eq_one_iff_eq hy).1 (key _ (by rw [div_pow, h, div_self (pow_ne_zero 3 hy)]))
  have hcube : ∀ y : F, ∃ r : F, r ^ 3 = y := Finite.injective_iff_surjective.mp (fun x y h => hinj x y h)
  have hdich (γ : F) : ∃ z : F, z ^ 2 + z = γ ∨ z ^ 2 + z + 1 = γ := by
    have hB (z : F) (hz : z ^ 2 + z = 1) : False := by
      have h1 := hinj z 1 (by rw [one_pow]; linear_combination (z + 1) * hz - z ^ 2 * h2)
      rw [h1] at hz; exact one_ne_zero (by linear_combination hz : (1 : F) = 0)
    have hker (a b : F) (h : a ^ 2 + a = b ^ 2 + b) : a = b ∨ a = b + 1 := by
      rcases mul_eq_zero.mp (by linear_combination h : (a - b) * (a + b + 1) = 0) with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (by linear_combination h1 - (b + 1) * h2)
    let I := (univ : Finset F).image fun z : F => z ^ 2 + z
    have hc : Fintype.card F ≤ 2 * I.card := by
      have h := card_le_mul_card_image (f := fun z : F => z ^ 2 + z) (univ : Finset F) 2 fun y hy => by
        obtain ⟨z0, -, hz0⟩ := mem_image.mp hy
        refine (card_le_card fun z hz => ?_).trans (card_le_two (a := z0) (b := z0 + 1))
        rw [mem_filter] at hz; rw [mem_insert, mem_singleton]; exact hker z z0 (hz.2.trans hz0.symm)
      rwa [card_univ] at h
    have hdj : Disjoint I (I.image fun y : F => y + 1) := disjoint_left.2 fun y hy hy' => by
      obtain ⟨z, -, hz⟩ := mem_image.mp hy; obtain ⟨y', hy'', hyy⟩ := mem_image.mp hy'; obtain ⟨z', -, hz'⟩ := mem_image.mp hy''
      exact hB (z + z') (by linear_combination hz - hyy - hz' + (z * z' + z' ^ 2 + z') * h2)
    have hu : I ∪ I.image (fun y : F => y + 1) = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (by rw [card_union_of_disjoint hdj, card_image_of_injective _ (add_left_injective (1 : F))]; omega))
    rcases mem_union.mp (hu.symm ▸ mem_univ γ) with h | h
    · obtain ⟨z, -, hz⟩ := mem_image.mp h; exact ⟨z, Or.inl hz⟩
    · obtain ⟨y', hy', hyy⟩ := mem_image.mp h; obtain ⟨z, -, hz⟩ := mem_image.mp hy'; exact ⟨z, Or.inr (by rw [hz, hyy])⟩
  have hpc : Fintype.card (K1 × K2) = Fintype.card F := by
    rw [hF, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_add]; congr 1; omega
  have hsc : Fintype.card (F × F × ZMod 2) = Fintype.card (Fin (4 * k + 3) → ZMod 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, hF, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ, ← pow_add]; congr 1; omega
  let pair := Fintype.equivOfCardEq hpc; let encS := Fintype.equivOfCardEq hsc
  let lA1 : M → F := Sum.elim id fun _ => 0
  let lA3 : M → F := Sum.elim (fun u => u ^ 3) fun _ => 0
  let lB1 : M → F := Sum.elim (fun _ => 0) (Sum.elim id fun _ => 0)
  let lB3 : M → F := Sum.elim (fun _ => 0) (Sum.elim (fun v => v ^ 3) fun _ => 0)
  let lT1 : M → K1 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim id fun _ => 0))
  let lT2 : M → K2 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id))
  let lP : M → ZMod 2 := Sum.elim (fun _ => 1) fun _ => 0
  let Ψ (w : M → ZMod 2) : Fin (4 * k + 3) → ZMod 2 :=
    encS (st lA1 w + st lB1 w, st lA3 w + (st lA1 w) ^ 3 + st lB3 w + pair (st lT1 w, st lT2 w), st lP w)
  have hΨ (x : M → ZMod 2) (t : Fin (4 * k + 3) → ZMod 2) : ∃ b : M → ZMod 2, hammingNorm b ≤ 2 ∧ Ψ (x + b) = t := by
    rcases ht : encS.symm t with ⟨a, bt, π⟩
    set A1 := st lA1 x; set A3 := st lA3 x; set B1 := st lB1 x; set B3 := st lB3 x
    set T1 := st lT1 x; set T2 := st lT2 x; set P := st lP x
    have hcore : ∃ i j : M,
        A1 + lA1 i + lA1 j + (B1 + lB1 i + lB1 j) = a ∧
        A3 + lA3 i + lA3 j + (A1 + lA1 i + lA1 j) ^ 3 + (B3 + lB3 i + lB3 j) +
          pair (T1 + lT1 i + lT1 j, T2 + lT2 i + lT2 j) = bt ∧ P + lP i + lP j = π := by
      by_cases hp : P = π
      · by_cases hA : A1 + B1 = a
        · obtain ⟨⟨j1, j2⟩, hj⟩ := pair.surjective (bt - (A3 + A1 ^ 3 + B3))
          refine ⟨Sum.inr (Sum.inr (Sum.inl (j1 - T1))), Sum.inr (Sum.inr (Sum.inr (j2 - T2))), ?_, ?_, ?_⟩
          · simp only [lA1, lB1, Sum.elim_inr, add_zero]; exact hA
          · simp only [lA1, lA3, lB3, lT1, lT2, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq]
            rw [show T1 + (j1 - T1) = j1 by abel, show T2 + (j2 - T2) = j2 by abel, hj]; ring
          · simp only [lP, Sum.elim_inr, add_zero]; exact hp
        · have hα : a - A1 - B1 ≠ 0 := fun h => hA (by linear_combination -h)
          have hα3 : (a - A1 - B1) ^ 3 ≠ 0 := pow_ne_zero 3 hα
          obtain ⟨z, hz | hz⟩ := hdich ((bt - A3 - B3 - pair (T1, T2) - A1 ^ 3) / (a - A1 - B1) ^ 3)
          · have hβ : (a - A1 - B1) ^ 3 * (z ^ 2 + z) = bt - A3 - B3 - pair (T1, T2) - A1 ^ 3 := by rw [hz, mul_div_cancel₀ _ hα3]
            refine ⟨Sum.inl ((a - A1 - B1) * z - A1), Sum.inl ((a - A1 - B1) - (a - A1 - B1) * z + A1), ?_, ?_, ?_⟩
            · simp only [lA1, lB1, Sum.elim_inl, add_zero, id_eq]; ring
            · simp only [lA1, lA3, lB3, lT1, lT2, Sum.elim_inl, add_zero, id_eq]
              linear_combination hβ + ((a - A1 - B1) ^ 3 - 2 * (a - A1 - B1) ^ 3 * z + (a - A1 - B1) ^ 3 * z ^ 2 +
                3 * A1 * (a - A1 - B1) * ((a - A1 - B1) - (a - A1 - B1) * z + A1)) * h2
            · simp only [lP, Sum.elim_inl]; rw [← hp]; exact (by decide : ∀ q : ZMod 2, q + 1 + 1 = q) P
          · have hβ : (a - A1 - B1) ^ 3 * (z ^ 2 + z + 1) = bt - A3 - B3 - pair (T1, T2) - A1 ^ 3 := by rw [hz, mul_div_cancel₀ _ hα3]
            refine ⟨Sum.inr (Sum.inl ((a - A1 - B1) * z)), Sum.inr (Sum.inl ((a - A1 - B1) - (a - A1 - B1) * z)), ?_, ?_, ?_⟩
            · simp only [lA1, lB1, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq]; ring
            · simp only [lA1, lA3, lB3, lT1, lT2, Sum.elim_inl, Sum.elim_inr, add_zero]
              linear_combination hβ + ((a - A1 - B1) ^ 3 * (z ^ 2 - 2 * z)) * h2
            · simp only [lP, Sum.elim_inr, add_zero]; exact hp
      · obtain ⟨r, hr⟩ := hcube ((bt - A3 - B3 - pair (T1, T2) - A1 ^ 3) + (a - B1) ^ 3 - (a - A1 - B1) ^ 3)
        refine ⟨Sum.inl (r - (a - B1)), Sum.inr (Sum.inl ((a - A1 - B1) - (r - (a - B1)))), ?_, ?_, ?_⟩
        · simp only [lA1, lB1, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq]; ring
        · simp only [lA1, lA3, lB3, lT1, lT2, Sum.elim_inl, Sum.elim_inr, add_zero, id_eq]
          linear_combination hr - 3 * (r - (a - B1)) * (a - A1 - B1) * (a - B1) * h2
        · simp only [lP, Sum.elim_inl, Sum.elim_inr, add_zero]; exact (by decide : ∀ p q : ZMod 2, p ≠ q → p + 1 = q) P π hp
    obtain ⟨i, j, h1, h2', h3⟩ := hcore
    refine ⟨(Pi.single i (1 : ZMod 2) : M → ZMod 2) + (Pi.single j (1 : ZMod 2) : M → ZMod 2), norm2 i j, ?_⟩
    dsimp only [Ψ]; simp only [st_fl2]; rw [h1, h2', h3, ← ht]; exact encS.apply_symm_apply t
  have hm : Fintype.card M = mlen k := by
    unfold mlen; rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, hF, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  let e : M ⊕ Fin (4 * k + 3) ≃ Fin (mlen k + (4 * k + 3)) :=
    (Equiv.sumCongr ((Fintype.equivFin M).trans (finCongr hm)) (Equiv.refl _)).trans finSumFinEquiv
  let enc (x : M → ZMod 2) : 𝔽₂ (mlen k + (4 * k + 3)) := fun i => Sum.elim x (Ψ x) (e.symm i)
  refine ⟨univ.image enc, card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fun, ZMod.card, hm])), ?_⟩
  rw [IsCoveringFinset, eq_univ_iff_forall]; intro z
  obtain ⟨b, hb, hbΨ⟩ := hΨ (fun j => z (e (Sum.inl j))) (fun j => z (e (Sum.inr j)))
  refine mem_add.2 ⟨enc ((fun j => z (e (Sum.inl j))) + b), mem_image_of_mem _ (mem_univ _),
    fun i => Sum.elim b (fun _ => (0 : ZMod 2)) (e.symm i), ?_, ?_⟩
  · rw [hammingBallFinset, mem_filter]
    refine ⟨mem_univ _, le_trans ((card_le_card (t := (univ.filter fun j => b j ≠ 0).image (fun j => e (Sum.inl j))) fun i hi => ?_).trans card_image_le) hb⟩
    rw [mem_filter] at hi; obtain ⟨y, rfl⟩ := e.surjective i; dsimp only at hi; rw [Equiv.symm_apply_apply] at hi
    rcases y with j | j
    · exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hi.2⟩, rfl⟩
    · exact absurd rfl hi.2
  · funext i; obtain ⟨y, rfl⟩ := e.surjective i
    rcases y with j | j
    · simp only [enc, Pi.add_apply, Equiv.symm_apply_apply, Sum.elim_inl]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [enc, Pi.add_apply, Equiv.symm_apply_apply, Sum.elim_inr, add_zero]; exact congrFun hbΨ j

end OMA.G40

theorem OMA.solution : type_of% @Green40.green_40.variants.arbitrary_subsets_sanity_f_tilde_two := by
  open OMA.G40 in
  show Green40.f_tilde 2 = 1; unfold Green40.f_tilde; apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨t, ht⟩ := ENNReal.exists_inv_nat_lt (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne')
    have hfq : ∃ᶠ n in Filter.atTop, minDensityFinset n 2 ≤ 1 + ((t + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Filter.frequently_atTop]; intro N0
      set k := N0 + 8 * (t + 1) + 8
      set n := mlen k + (4 * k + 3)
      have hks : k < 2 ^ k := Nat.lt_two_pow_self
      have hAr : (1 + n + n.choose 2) * (t + 1) ≤ 2 ^ (4 * k + 3) * (t + 2) := by
        have e1 : 2 ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by ring
        have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have e3 : 2 ^ (4 * k + 3) = 8 * (2 ^ k) ^ 4 := by ring
        dsimp only [n, mlen]; rw [e1, e2, e3]; clear e1 e2 e3
        generalize 2 ^ k = s at hks ⊢; generalize hn : 2 * s ^ 2 + (2 * s ^ 2 + (s + 2 * s)) + (4 * k + 3) = m
        have hs : 8 * (t + 1) + 9 ≤ s := by omega
        have hc : 2 * m.choose 2 ≤ m * m := by rw [Nat.choose_two_right]; have := Nat.mul_le_mul_left m (Nat.sub_le m 1); omega
        have hb : 2 * (1 + m + m.choose 2) ≤ (m + 1) ^ 2 + 1 := by nlinarith [hc]
        have hn1 : m + 1 ≤ 4 * s ^ 2 + 8 * s := by rw [← hn]; nlinarith [hks]
        have hbt : 2 * (1 + m + m.choose 2) * (t + 1) ≤ ((4 * s ^ 2 + 8 * s) ^ 2 + 1) * (t + 1) :=
          Nat.mul_le_mul_right _ (hb.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hn1 2) 1))
        have h2 : 16 * s ^ 3 * (8 * (t + 1) + 8) ≤ 16 * s ^ 3 * s := Nat.mul_le_mul_left _ (by omega)
        have h3 : s ^ 2 * (t + 1) ≤ s ^ 3 * (t + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
        have h4 : t + 1 ≤ s ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) s)
        nlinarith [hbt, h2, h3, h4]
      obtain ⟨V, hVc, hVcov⟩ := ex_code k
      have hcb : Nat.card (hammingBall n 2) ≤ 1 + n + n.choose 2 := by
        classical
        let U := (univ : Finset (Fin n)); let S := (U.powersetCard 0 ∪ U.powersetCard 1) ∪ U.powersetCard 2
        let sp (x : hammingBall n 2) := U.filter fun i => x.val i ≠ 0
        have hs (x : hammingBall n 2) : sp x ∈ S := by
          have : (sp x).card ≤ 2 := x.property; have hc : (sp x).card = 0 ∨ (sp x).card = 1 ∨ (sp x).card = 2 := by omega
          simpa [S, U, mem_powersetCard, or_assoc] using hc
        have hi : Function.Injective fun x : hammingBall n 2 => (⟨sp x, hs x⟩ : ↥S) := fun x y h => Subtype.ext <| funext fun i =>
          (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ (by have hsp : sp x = sp y := congrArg Subtype.val h; simpa [sp, U] using show i ∈ sp x ↔ i ∈ sp y by rw [hsp])
        calc Nat.card (hammingBall n 2) ≤ S.card := by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective _ hi
          _ ≤ ((U.powersetCard 0).card + (U.powersetCard 1).card) + (U.powersetCard 2).card := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
          _ = _ := by simp [U, card_powersetCard]
      have hnat : V.card * Nat.card (hammingBall n 2) * (t + 1) ≤ 2 ^ n * (t + 2) := by
        calc _ ≤ 2 ^ mlen k * (1 + n + n.choose 2) * (t + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hVc hcb)
          _ = 2 ^ mlen k * ((1 + n + n.choose 2) * (t + 1)) := by ring
          _ ≤ 2 ^ mlen k * (2 ^ (4 * k + 3) * (t + 2)) := Nat.mul_le_mul_left _ hAr
          _ = 2 ^ n * (t + 2) := by dsimp only [n]; rw [pow_add]; ring
      refine ⟨n, by omega, (iInf₂_le V hVcov).trans ?_⟩
      have ht0 : ((t + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero t)
      have ht' : ((t + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have h1 : ((V.card * Nat.card (hammingBall n 2) : ℕ) : ℝ≥0∞) * (t + 1 : ℕ) ≤ (2 ^ n : ℕ) * ((t + 1 : ℕ) + 1) := by
        rw [show t + 2 = (t + 1) + 1 by omega] at hnat
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using Nat.cast_le (α := ℝ≥0∞).2 hnat
      have hdn : ((V.card * Nat.card (hammingBall n 2) : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ 1 + ((t + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.div_le_of_le_mul <| calc
          _ = ((V.card * Nat.card (hammingBall n 2) : ℕ) : ℝ≥0∞) * (t + 1 : ℕ) * ((t + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel ht0 ht', mul_one]
          _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * ((t + 1 : ℕ) + 1) * ((t + 1 : ℕ) : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = (1 + ((t + 1 : ℕ) : ℝ≥0∞)⁻¹) * (2 ^ n : ℕ) := by rw [mul_assoc, add_mul, ENNReal.mul_inv_cancel ht0 ht', one_mul, mul_comm]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hdn
    refine (Filter.liminf_le_of_frequently_le' hfq).trans ?_
    exact add_le_add le_rfl (le_trans (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_succ t))) ht.le)
  · refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n => le_iInf₂ fun V hV => ?_)
    have h1 : (V + hammingBallFinset n 2).card ≤ V.card * (hammingBallFinset n 2).card := card_add_le
    have hbe : Nat.card (hammingBall n 2) = (hammingBallFinset n 2).card := by
      rw [show hammingBall n 2 = ↑(hammingBallFinset n 2) by ext x; simp [hammingBall, hammingBallFinset],
        Nat.card_coe_set_eq, Set.ncard_coe_finset]
    unfold IsCoveringFinset at hV
    rw [hV, card_univ, ← hbe, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast h1
