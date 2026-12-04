import OMAStatements.S_mo_62498

namespace D8BinaryFactorDP
open Polynomial OMA.S_mo_62498
open Classical

lemma length_samples (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) :
    (samples xs k a).length=xs.length.choose k := by
  induction xs generalizing k a with
  | nil => cases k <;> simp [samples]
  | cons x xs ih =>
    cases k with
    | zero => simpa [samples] using ih 0 a
    | succ k =>
      simp only [samples,List.length_append,ih,List.length_cons,Nat.choose_succ_succ']
      exact Nat.add_comm _ _

lemma coprime_mod_shift (M a q : BinaryPoly) :
    IsCoprime M (a %ₘ M+q) ↔ IsCoprime M (a+q) := by
  have he : (a %ₘ M+q)+M*(a /ₘ M)=a+q := by
    rw [add_right_comm,modByMonic_add_div]
  rw [← he,IsCoprime.add_mul_left_right_iff]

lemma correct_count (M : BinaryPoly) (xs : List BinaryPoly) :
    ∀ (k : ℕ) (a r : BinaryPoly),
      (∀ q : BinaryPoly,IsCoprime M (a+q) ↔ IsCoprime M (r+q)) →
      ((samples xs k a).filter (fun p => decide (¬ IsCoprime M p))).length =
        countHits M xs k r := by
  classical
  induction xs with
  | nil =>
    intro k a r h
    have hc : IsCoprime M a ↔ IsCoprime M r := by simpa using h 0
    cases k <;> by_cases hr : IsCoprime M r <;>
      simp [samples,countHits,List.filter_singleton,hc,hr]
  | cons x xs ih =>
    intro k a r h
    cases k with
    | zero => simpa only [samples,countHits] using ih 0 a r h
    | succ k =>
      have ht : ∀ q : BinaryPoly,
          IsCoprime M ((a+x)+q) ↔ IsCoprime M (((r+x) %ₘ M)+q) := by
        intro q
        have hs : IsCoprime M ((a+x)+q) ↔ IsCoprime M ((r+x)+q) := by
          simpa only [add_assoc] using h (x+q)
        exact hs.trans (coprime_mod_shift M (r+x) q).symm
      simp only [samples,List.filter_append,List.length_append,countHits]
      rw [ih (k+1) a r h,ih k (a+x) ((r+x) %ₘ M) ht]

lemma product_hit (F : Finset BinaryPoly) (hF : ∀ q ∈ F,Irreducible q)
    (p : BinaryPoly) :
    (∃ q ∈ F,q ∣ p) ↔ ¬ IsCoprime (∏ q ∈ F,q) p := by
  classical
  rw [IsCoprime.prod_left_iff]
  simp only [not_forall]
  constructor
  · rintro ⟨q,hq,hdiv⟩
    exact ⟨q,hq,(hF q hq).dvd_iff_not_isCoprime.1 hdiv⟩
  · rintro ⟨q,hq,hcop⟩
    exact ⟨q,hq,(hF q hq).dvd_iff_not_isCoprime.2 hcop⟩

lemma whole : ∀ (lo hi d w : ℕ) (F : Finset BinaryPoly),
      (∀ p,p ∈ F ↔ Irreducible p ∧ lo ≤ p.natDegree ∧ p.natDegree ≤ hi) →
      let M := ∏ p ∈ F,p
      let powers : List BinaryPoly := (List.range d).map (fun i => X^i)
      let choices := samples powers w (X^d)
      choices.length=d.choose w ∧
      ((choices.filter (fun p => decide (∃ q ∈ F,q ∣ p))).length : ℚ)/(d.choose w : ℚ)=
        (countHits M powers w ((X^d) %ₘ M) : ℚ)/(d.choose w : ℚ) := by
  classical
  intro lo hi d w F hF
  dsimp only
  constructor
  · simpa using length_samples ((List.range d).map (fun i => (X : BinaryPoly)^i)) w (X^d)
  · have hh : ∀ p : BinaryPoly,
        decide (∃ q ∈ F,q ∣ p)=decide (¬ IsCoprime (∏ q ∈ F,q) p) := by
      intro p
      simp only [product_hit F (fun q hq => ((hF q).1 hq).1) p]
    simp only [hh]
    have hc := correct_count (∏ q ∈ F,q) ((List.range d).map (fun i => X^i)) w (X^d)
      ((X^d) %ₘ (∏ q ∈ F,q)) (fun q => (coprime_mod_shift _ _ q).symm)
    rw [hc]

end D8BinaryFactorDP

theorem OMA.solution : type_of% @OMA.S_mo_62498.main := D8BinaryFactorDP.whole
