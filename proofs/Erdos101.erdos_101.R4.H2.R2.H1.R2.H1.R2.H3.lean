import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H3`.

Let `B = A.filter (fun a => ∀ p ∈ S a, eval (fun j => p j) F = 0)`, so `c * |A| ≤ |B|`. Since `F ≠ 0`
has `totalDegree ≤ d < k = d + 2`, its support lies inside the exponent box `I = Fin k × Fin k`,
yielding a nonzero coefficient vector `v : I → ℝ`. For any tuple `t : I → ↥A` landing entirely in
`B` and any choice `p : I → ℝ²` with `p i ∈ S (t i).val`, the square monomial evaluation matrix
`M i j = (p i 0)^j.1 * (p i 1)^j.2` satisfies `(M.mulVec v) i = eval (p i) F = 0` for every `i : I`.
Hence `M.mulVec` is not injective, so `M` is not a unit and its rows are linearly dependent. Thus
all `|B|^(k * k)` tuples landing in `B` belong to the filtered set, giving the lower bound
`c^(k * k) * |A|^(k * k) ≤ |B|^(k * k)`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H3 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H3]
  intro α A S d c hc F hF hFdeg hBcard
  let k : ℕ := d + 2
  let I := Fin k × Fin k
  let B : Finset α := A.filter (fun a => ∀ p ∈ S a, MvPolynomial.eval (fun j => p j) F = 0)
  change c ^ (k * k) * (A.card : ℝ) ^ (k * k) ≤
    ((Finset.univ.filter (fun t : I → ↥A =>
      ∀ p : I → EuclideanSpace ℝ (Fin 2), (∀ i, p i ∈ S (t i).val) →
        ¬ LinearIndependent ℝ (fun i (j : I) =>
          (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))).card : ℝ)
  let enc : I → (Fin 2 →₀ ℕ) := fun j => Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val
  have henc0 : ∀ j : I, enc j 0 = j.1.val := by
    intro j
    dsimp only [enc]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
  have henc1 : ∀ j : I, enc j 1 = j.2.val := by
    intro j
    dsimp only [enc]
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add]
  have henc_inj : Function.Injective enc := by
    intro j1 j2 heq
    have h0 : j1.1.val = j2.1.val := by
      rw [← henc0 j1, ← henc0 j2, heq]
    have h1 : j1.2.val = j2.2.val := by
      rw [← henc1 j1, ← henc1 j2, heq]
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hsupp : F.support ⊆ Finset.univ.image enc := by
    intro s hs
    have hsum : s 0 + s 1 ≤ d := by
      have hle : s.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hs).trans hFdeg
      have hsf : s.sum (fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    refine Finset.mem_image.mpr ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), Finset.mem_univ _, ?_⟩
    ext r
    fin_cases r
    · exact henc0 _
    · exact henc1 _
  let v : I → ℝ := fun j => MvPolynomial.coeff (enc j) F
  have hv_ne : v ≠ 0 := by
    have hne : F.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hF)
    obtain ⟨s, hs⟩ := hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsupp hs)
    intro hv0
    have hcj : MvPolynomial.coeff (enc j) F = 0 := congrFun hv0 j
    exact (MvPolynomial.mem_support_iff.mp hs) hcj
  let embed : (I → ↥B) → (I → ↥A) :=
    fun u i => ⟨(u i).val, (Finset.mem_filter.mp (u i).property).1⟩
  have hembed_inj : Function.Injective embed := by
    intro u1 u2 heq
    funext i
    have h := congrArg Subtype.val (congrFun heq i)
    exact Subtype.ext h
  have hsub : (Finset.univ : Finset (I → ↥B)).image embed ⊆
      Finset.univ.filter (fun t : I → ↥A =>
        ∀ p : I → EuclideanSpace ℝ (Fin 2), (∀ i, p i ∈ S (t i).val) →
          ¬ LinearIndependent ℝ (fun i (j : I) =>
            (p i 0) ^ j.1.val * (p i 1) ^ j.2.val)) := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
    let M : Matrix I I ℝ := Matrix.of (fun i j => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val)
    have hMv : M.mulVec v = 0 := by
      funext i
      have heval0 : MvPolynomial.eval (fun r => p i r) F = 0 :=
        (Finset.mem_filter.mp (u i).property).2 (p i) (hp i)
      have heval_sum : MvPolynomial.eval (fun r => p i r) F = ∑ j : I, M i j * v j := by
        rw [MvPolynomial.eval_eq']
        have hext :
            ∑ s ∈ F.support, MvPolynomial.coeff s F * ∏ r : Fin 2, (p i r) ^ s r =
            ∑ s ∈ Finset.univ.image enc, MvPolynomial.coeff s F * ∏ r : Fin 2, (p i r) ^ s r := by
          refine Finset.sum_subset hsupp fun s _ hsnot => ?_
          rw [MvPolynomial.notMem_support_iff.mp hsnot, zero_mul]
        rw [hext, Finset.sum_image (fun a _ b _ h => henc_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_two, henc0 j, henc1 j, mul_comm]
        rfl
      change ∑ j : I, M i j * v j = 0
      exact heval_sum.symm.trans heval0
    intro hli
    have hunit : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hli
    have hinjM : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    exact hv_ne (hinjM (hMv.trans (Matrix.mulVec_zero M).symm))
  have hcard_le : B.card ^ (k * k) ≤
      (Finset.univ.filter (fun t : I → ↥A =>
        ∀ p : I → EuclideanSpace ℝ (Fin 2), (∀ i, p i ∈ S (t i).val) →
          ¬ LinearIndependent ℝ (fun i (j : I) =>
            (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))).card := by
    calc
      B.card ^ (k * k)
          = Fintype.card (I → ↥B) := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
      _ = ((Finset.univ : Finset (I → ↥B)).image embed).card := by
            rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ]
      _ ≤ _ := Finset.card_le_card hsub
  have hBcard' : c * (A.card : ℝ) ≤ (B.card : ℝ) := hBcard
  calc
    c ^ (k * k) * (A.card : ℝ) ^ (k * k)
        = (c * (A.card : ℝ)) ^ (k * k) := (mul_pow c (A.card : ℝ) (k * k)).symm
    _ ≤ (B.card : ℝ) ^ (k * k) := pow_le_pow_left₀ (by positivity) hBcard' (k * k)
    _ ≤ _ := by exact_mod_cast hcard_le
