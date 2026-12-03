import OMAStatements.S_arxiv_2103_05618

namespace OMA.X_arxiv_2103_05618

open MvPolynomial OMA.S_arxiv_2103_05618

/-- The monomial function `x ↦ ∏ₖ xₖ ^ αₖ` on `V`. -/
def mono {K : Type} [Field K] {n : ℕ} (V : Set (Fin n → K)) (α : Fin n → ℕ) : V → K :=
  fun x => ∏ k, (x.val k) ^ (α k)

/-- The exponents of slot `i`. -/
def ex {r n : ℕ} (i : Fin (r + 1)) (s : (Fin (r + 1) × Fin n) →₀ ℕ) : Fin n → ℕ :=
  fun k => s (i, k)

theorem col_eq {K : Type} [Field K] {n r : ℕ} {V : Set (Fin n → K)}
    (f : MvPolynomial (Fin (r + 1) × Fin n) K) (i : Fin (r + 1)) (y : Fin r → V) :
    flatteningColumn (V := V) f i y = ∑ s ∈ f.support,
      (f.coeff s * ∏ j : Fin r, ∏ k, ((y j).val k) ^ (s (i.succAbove j, k))) • mono V (ex i s) := by
  funext x
  unfold flatteningColumn
  rw [eval_eq', Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_prod_type, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul,
    mono, ex]
  ring

/-- Stars and bars: an exponent vector of degree at most `d` as a multiset of size `d`. -/
def toSym {n : ℕ} (d : ℕ) (α : Fin n → ℕ) : Multiset (Option (Fin n)) :=
  ∑ k, α k • {some k} + (d - ∑ k, α k) • {none}

theorem toSym_card {n : ℕ} (d : ℕ) (α : Fin n → ℕ) (h : ∑ k, α k ≤ d) :
    Multiset.card (toSym d α) = d := by
  unfold toSym
  simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton,
    mul_one]
  omega

theorem toSym_count {n : ℕ} (d : ℕ) (α : Fin n → ℕ) (k : Fin n) :
    Multiset.count (some k) (toSym d α) = α k := by
  unfold toSym
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
  simp [Multiset.count_nsmul, Multiset.count_singleton]

theorem card_le {n : ℕ} (d : ℕ) (E : Finset (Fin n → ℕ)) (hE : ∀ α ∈ E, ∑ k, α k ≤ d) :
    E.card ≤ (n + d).choose d := by
  classical
  let F : (Fin n → ℕ) → Sym (Option (Fin n)) d := fun α =>
    if h : ∑ k, α k ≤ d then Sym.mk (toSym d α) (toSym_card d α h) else Sym.replicate d none
  have hinj : Set.InjOn F E := by
    intro a ha b hb hab
    have e1 : (F a).val = toSym d a := by
      simp only [F, dif_pos (hE a ha)]
    have e2 : (F b).val = toSym d b := by
      simp only [F, dif_pos (hE b hb)]
    have := congrArg Subtype.val hab
    rw [e1, e2] at this
    funext k
    rw [← toSym_count d a k, ← toSym_count d b k]
    exact congrArg (Multiset.count (some k)) this
  have h1 := Finset.card_le_card_of_injOn F (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin] at h1
  simpa [Nat.add_sub_cancel] using h1

theorem X_main : ∀ (K : Type) [Field K], ∀ (n r d : ℕ) (V : Set (Fin n → K)),
    V.Finite → ∀ (f : MvPolynomial (Fin (r + 1) × Fin n) K),
    f.totalDegree ≤ d → ∀ i : Fin (r + 1),
      Module.finrank K (Submodule.span K
        (Set.range (flatteningColumn (V := V) f i))) ≤ (n + d).choose d := by
  intro K _ n r d V hV f hf i
  classical
  have : Finite V := hV.to_subtype
  let E : Finset (Fin n → ℕ) := f.support.image (ex i)
  have hspan : Submodule.span K (Set.range (flatteningColumn (V := V) f i)) ≤
      Submodule.span K ((E.image (mono V) : Finset (V → K)) : Set (V → K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [col_eq]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, E]
    exact ⟨ex i s, ⟨s, hs, rfl⟩, rfl⟩
  have hE : ∀ α ∈ E, ∑ k, α k ≤ d := by
    intro α hα
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hα
    refine le_trans ?_ (le_trans (le_totalDegree hs) hf)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun j => ∑ k, s (j, k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  calc Module.finrank K (Submodule.span K (Set.range (flatteningColumn (V := V) f i)))
      ≤ Module.finrank K (Submodule.span K ((E.image (mono V) : Finset (V → K)) : Set (V → K))) :=
        Submodule.finrank_mono hspan
    _ ≤ (E.image (mono V)).card := finrank_span_finset_le_card _
    _ ≤ E.card := Finset.card_image_le
    _ ≤ (n + d).choose d := card_le d E hE

end OMA.X_arxiv_2103_05618

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := OMA.X_arxiv_2103_05618.X_main
