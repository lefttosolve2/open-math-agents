import OMAStatements.S_arxiv_2005_07581

/-!
Full Abel/Dirichlet bound for nonnegative monotone weights on integer
intervals, including both monotonicity directions and negative endpoints.
Source: Daniel Eceizabarrena and Renato Lucà, Convergence over fractals
for the periodic Schrödinger equation, Lemma 2.3, equations 2.11–2.12;
arXiv:2005.07581v3; Analysis & PDE15(7)(2022)1775–1805,
DOI10.2140/apde.2022.15.1775 (refereed journal).
Uses: #140439 — @yhay81 supplied the canonical statement.

All proof code below is newly written. An integer-endpoint induction proves
summation by parts; nonnegative differences telescope in the norm bound.
A proved finite-sum bijection k -> -k gives the increasing case. The exact
root is this lemma, not the PDE regularity conjecture from the abstract.
-/

open scoped BigOperators
open Finset

namespace OMA.Abel200507581

lemma sum_Icc_next {E : Type*} [AddCommMonoid E] (f : ℤ → E)
    {l r : ℤ} (h : l ≤ r) :
    (∑ k∈Icc l (r+1), f k) = (∑ k∈Icc l r, f k)+f (r+1) := by
  have hs : Icc l (r+1)=insert (r+1) (Icc l r) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hs, sum_insert (by simp)]
  exact add_comm _ _

lemma sum_Ico_next {E : Type*} [AddCommMonoid E] (f : ℤ → E)
    {l r : ℤ} (h : l ≤ r) :
    (∑ k∈Ico l (r+1), f k) = (∑ k∈Ico l r, f k)+f r := by
  have hs : Ico l (r+1)=insert r (Ico l r) := by
    ext k
    simp only [mem_Ico, mem_insert]
    omega
  rw [hs, sum_insert (by simp)]
  exact add_comm _ _

lemma differences (a : ℤ → ℝ) {l r : ℤ} (h : l ≤ r) :
    (∑ k∈Ico l r, (a k-a (k+1)))=a l-a r := by
  induction r, h using Int.leInduction with
  | base => simp
  | succ r h ih =>
    rw [sum_Ico_next _ h, ih]
    ring

lemma prefix_parts (a : ℤ → ℝ) (b : ℤ → ℂ) {l r : ℤ} (h : l ≤ r) :
    (∑ k∈Icc l r, (a k:ℂ)*b k) =
      (a r:ℂ)*(∑ k∈Icc l r, b k) +
      ∑ k∈Ico l r, ((a k-a (k+1):ℝ):ℂ)*(∑ j∈Icc l k, b j) := by
  induction r, h using Int.leInduction with
  | base => simp
  | succ r h ih =>
    rw [sum_Icc_next _ h, sum_Icc_next _ h, sum_Ico_next _ h, ih]
    push_cast
    ring

lemma sum_reflect {E : Type*} [AddCommMonoid E] (f : ℤ → E) (l r : ℤ) :
    (∑ k∈Icc (-r) (-l), f (-k)) = ∑ k∈Icc l r, f k := by
  apply sum_bij (fun k _ => -k)
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro j hj
    refine ⟨-j, ?_, by simp⟩
    simp only [mem_Icc] at hj ⊢
    omega
  · intro k hk
    rfl

lemma norm_weight (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (C : ℝ) (hz : ‖z‖ ≤ C) :
    ‖(t:ℂ)*z‖  ≤  t*C := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hz ht

lemma antitone_bound (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (ha : ∀ k, L ≤ k → k ≤ R → 0 ≤ a k)
    (hb : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k∈Icc m n, b k‖ ≤ C)
    (hdec : ∀ k, L ≤ k → k+1 ≤ R → a (k+1) ≤ a k)
    (l r : ℤ) (hL : L ≤ l) (hlr : l ≤ r) (hR : r ≤ R) :
    ‖∑ k∈Icc l r, (a k:ℂ)*b k‖ ≤ C*a l := by
  rw [prefix_parts a b hlr]
  have hd : ∀ k∈Ico l r, 0 ≤ a k-a (k+1) := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
    exact sub_nonneg.mpr (hdec k (by omega) (by omega))
  calc
    _  ≤  ‖(a r:ℂ)*(∑ k∈Icc l r, b k)‖ +
        ∑ k∈Ico l r, ‖((a k-a (k+1):ℝ):ℂ)*(∑ j∈Icc l k,b j)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _  ≤  a r*C + ∑ k∈Ico l r, (a k-a (k+1))*C := by
      apply add_le_add
      · exact norm_weight _ (ha r (by omega) hR) _ C (hb l r hL hlr hR)
      · apply sum_le_sum
        intro k hk
        obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
        exact norm_weight _ (hd k (mem_Ico.mpr ⟨hk1,hk2⟩)) _ C
          (hb l k hL hk1 (by omega))
    _ = C*a l := by
      rw [← sum_mul, differences a hlr]
      ring

theorem full_target : ∀ (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ),
    (∀ k, L  ≤  k → k  ≤  R → 0  ≤  a k) →
    (∀ m n, L  ≤  m → m  ≤  n → n  ≤  R → ‖∑ k ∈ Icc m n, b k‖  ≤  C) →
    ((∀ k, L  ≤  k → k + 1  ≤  R → a (k + 1)  ≤  a k) →
      ∀ K1 K2, L  ≤  K1 → K1  ≤  K2 → K2  ≤  R →
        ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k‖  ≤  C * a K1) ∧
    ((∀ k, L  ≤  k → k + 1  ≤  R → a k  ≤  a (k + 1)) →
      ∀ K1 K2, L  ≤  K1 → K1  ≤  K2 → K2  ≤  R →
        ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k‖  ≤  C * a K2) := by
  intro a b C L R ha hb
  constructor
  · exact antitone_bound a b C L R ha hb
  · intro hinc l r hL hlr hR
    have har : ∀ k, -R ≤ k → k ≤ -L → 0 ≤ a (-k) := by
      intro k hk1 hk2
      exact ha (-k) (by omega) (by omega)
    have hbr : ∀ m n, -R ≤ m → m ≤ n → n ≤ -L →
        ‖∑ k∈Icc m n, b (-k)‖ ≤ C := by
      intro m n hm hmn hn
      have ht := hb (-n) (-m) (by omega) (by omega) (by omega)
      simpa only [← sum_reflect b (-n) (-m), neg_neg] using ht
    have hdecr : ∀ k, -R ≤ k → k+1 ≤ -L → a (-(k+1)) ≤ a (-k) := by
      intro k hk1 hk2
      have ht := hinc (-k-1) (by omega) (by omega)
      convert ht using 1 <;> congr 1 <;> ring
    have ht := antitone_bound (fun k => a (-k)) (fun k => b (-k)) C (-R) (-L)
      har hbr hdecr (-r) (-l) (by omega) (by omega) (by omega)
    simpa only [neg_neg, sum_reflect (fun k => (a k:ℂ)*b k) l r] using ht

end OMA.Abel200507581

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main :=
  OMA.Abel200507581.full_target
