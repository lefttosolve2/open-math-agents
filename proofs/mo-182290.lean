import OMAStatements.S_mo_182290
import Mathlib

/-!
# Conditional degree correlation in a Bernoulli graph

The covariance bound for the uniform oriented edge reduces this limit to concentration of its denominator. Equality partitions give the two leading moments, with the finite coefficients checked by the kernel. The definition of the statistic is from the MathOverflow question and statement PR 120432.
-/

section
open Finset SimpleGraph OMA.S_mo_182290
open scoped Classical
namespace GraphRatio

noncomputable def edges {n : ℕ} (G : Graph n) : Finset (Sym2 (Fin n)) := G.edgeFinset

lemma edges_eq {n : ℕ} (G : Graph n) [Fintype G.edgeSet] : edges G = G.edgeFinset := by
  ext; simp only [edges, mem_edgeFinset]

lemma in_edges {n : ℕ} {G : Graph n} {x : Sym2 (Fin n)} : x ∈ edges G ↔ x ∈ G.edgeSet :=
  mem_edgeFinset

private lemma restored {n : ℕ} {s : Finset (Sym2 (Fin n))}
    (hs : s ⊆ edges (⊤ : Graph n)) : edges (fromEdgeSet (↑s)) = s := by
  ext x
  simp only [edges, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨And.left, fun hx => ⟨hx, SimpleGraph.not_isDiag_of_mem_edgeSet _ (in_edges.mp (hs hx))⟩⟩

theorem expected_required {n : ℕ} (p : ℝ) (s : Finset (Sym2 (Fin n)))
    (hs : s ⊆ edges (⊤ : Graph n)) :
    expected n p (fun G => if s ⊆ edges G then 1 else 0) = p ^ s.card := by
  classical
  let u := edges (⊤ : Graph n)
  change s ⊆ u at hs
  have hu : u.card = n.choose 2 := by
    dsimp only [u]; rw [edges_eq, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have sub (G : Graph n) : edges G ⊆ u := by
    dsimp only [u]; rw [edges_eq G, edges_eq (⊤ : Graph n), edgeFinset_subset_edgeFinset]; exact le_top
  have undo (t : Finset (Sym2 (Fin n))) (ht : t ∈ (u \ s).powerset) :
      edges (fromEdgeSet (↑(s ∪ t))) = s ∪ t := by
    apply restored
    have ht' := mem_powerset.mp ht
    exact union_subset hs (Subset.trans ht' sdiff_subset)
  unfold expected
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  calc
    _ = ∑ t ∈ (u \ s).powerset, p^s.card * (p^t.card * (1-p)^((u \ s).card - t.card)) := by
      apply sum_bij' (fun (G : Graph n) _ => edges G \ s)
        (fun t _ => fromEdgeSet (↑(s ∪ t)))
      · intro G hG
        exact mem_powerset.mpr (fun e he => mem_sdiff.mpr ⟨sub G (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)
      · intro t ht
        exact mem_filter.mpr ⟨mem_univ _, (undo t ht).symm ▸ subset_union_left⟩
      · intro G hG
        have incl := (Finset.mem_filter.mp hG).2
        have eq : s ∪ (edges G \ s) = edges G := Finset.union_sdiff_of_subset incl
        rw [eq]; simp [edges, coe_edgeFinset]
      · intro t ht
        rw [undo t ht]
        have incl := mem_powerset.mp ht
        ext; grind
      · intro G hG
        have incl := (Finset.mem_filter.mp hG).2
        have le₁ := Finset.card_le_card incl
        have le₂ := Finset.card_le_card (sub G)
        rw [card_sdiff_of_subset incl, card_sdiff_of_subset hs]
        change p^(edges G).card * (1-p)^(n.choose 2 - (edges G).card) = _
        rw [← hu, ← mul_assoc, ← pow_add,
          show s.card + ((edges G).card - s.card) = (edges G).card by omega,
          show u.card - s.card - ((edges G).card - s.card) = u.card - (edges G).card by omega]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]; simp

theorem expected_one (n : ℕ) (p : ℝ) : expected n p (fun _ => 1) = 1 := by
  simpa using expected_required (n := n) p ∅ (empty_subset _)

end GraphRatio
end

section
open Finset OMA.S_mo_182290
open scoped Classical
namespace GraphRatio

private lemma correlation_bound {α : Type*} (s : Finset α) (x y : α → ℝ)
    (h₁ : ∑ a ∈ s, y a = ∑ a ∈ s, x a)
    (h₂ : ∑ a ∈ s, (y a)^2 = ∑ a ∈ s, (x a)^2) :
    |(s.card : ℝ) * (∑ a ∈ s, x a*y a) - (∑ a ∈ s, x a)^2| ≤
      s.card * (∑ a ∈ s, (x a)^2) - (∑ a ∈ s, x a)^2 := by
  have hsub := Finset.sum_nonneg (s := s) (fun a _ => sq_nonneg (x a-y a))
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, h₂] at hsub
  have hp := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun a => x a+y a)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    add_sq, mul_assoc, ← Finset.mul_sum, h₁, h₂] at hp
  apply abs_le.mpr
  constructor
  · nlinarith
  · have hs : (0:ℝ) ≤ s.card := by positivity
    nlinarith [mul_nonneg hs hsub]

private noncomputable def arcs {n : ℕ} (G : Graph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => G.Adj ij.1 ij.2

private lemma arc_sum {n : ℕ} (G : Graph n) (f : Fin n → Fin n → ℝ) :
    ∑ ij ∈ arcs G, f ij.1 ij.2 = ∑ i, ∑ j, if G.Adj i j then f i j else 0 := by
  classical
  simp only [arcs, Finset.sum_filter, Fintype.sum_prod_type]

private lemma row {n : ℕ} (G : Graph n) (f : Fin n → ℝ) (i : Fin n) :
    (∑ j, if G.Adj i j then f i else 0) = degree G i * f i := by
  classical
  rw [← Finset.sum_filter]
  have eq : (univ.filter fun j => G.Adj i j) = G.neighborFinset i := by ext; simp
  rw [eq]; simp [degree]

private lemma left_sum {n : ℕ} (G : Graph n) (f : Fin n → ℝ) :
    ∑ ij ∈ arcs G, f ij.1 = ∑ i, degree G i * f i := by
  rw [arc_sum G (fun i _ => f i)]
  simp_rw [row]

private lemma right_sum {n : ℕ} (G : Graph n) (f : Fin n → ℝ) :
    ∑ ij ∈ arcs G, f ij.2 = ∑ ij ∈ arcs G, f ij.1 := by
  rw [arc_sum G (fun _ j => f j), arc_sum G (fun i _ => f i), Finset.sum_comm]
  congr 1; ext i; congr 1; ext j
  rw [G.adj_comm]

theorem graph_correlation {n : ℕ} (G : Graph n) : |numerator G| ≤ denominator G := by
  classical
  let d := degree G
  have h := correlation_bound (arcs G) (fun e => d e.1) (fun e => d e.2)
    (right_sum G d) (right_sum G (fun i => (d i)^2))
  have size : ((arcs G).card : ℝ) = ∑ i, d i := by
    simpa [d] using left_sum G (fun _ => (1 : ℝ))
  rw [size, arc_sum G (fun i j => d i*d j), left_sum G d,
    left_sum G (fun i => (d i)^2)] at h
  simpa [d, numerator, denominator, ← sq, ← pow_succ', mul_one] using h

end GraphRatio
end

section
open Finset
noncomputable section
namespace GraphRatio

def mean {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ := ∑ i, w i*f i

private lemma mean_abs {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : α → ℝ) : |mean w f| ≤ mean w (fun i => |f i|) := by
  simpa [mean, abs_mul, abs_of_nonneg (hw _)] using
    Finset.abs_sum_le_sum_abs (fun i => w i*f i) univ

private lemma mean_mono {α : Type*} [Fintype α] {w f g : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) : mean w f ≤ mean w g := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

private lemma mean_sub {α : Type*} [Fintype α] (w f g : α → ℝ) :
    mean w (fun i => f i-g i) = mean w f - mean w g := by simp [mean, mul_sub, sum_sub_distrib]

theorem conditional_gap {α : Type*} [Fintype α] (w A B : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hone : mean w (fun _ => 1) = 1) (hAB : ∀ i, |A i| ≤ B i) (m : ℝ) :
    let r := fun i => A i / B i
    let q := mean w (fun i => if B i ≠ 0 then 1 else 0)
    let v := mean w (fun i => (1-B i/m)^2)
    |mean w r / q - mean w A / m| ≤ v + Real.sqrt v := by
  classical
  intro r q v
  let yes := fun i => if B i ≠ 0 then (1:ℝ) else 0
  have b0 i : 0 ≤ B i := (abs_nonneg _).trans (hAB i)
  have hr i : |r i| ≤ yes i := by
    by_cases h : B i = 0
    · simp [r,yes,h]
    · simp only [yes, h, ne_eq, not_false_eq_true, if_true, r, abs_div, abs_of_nonneg (b0 i)]
      exact (div_le_one₀ (lt_of_le_of_ne (b0 i) (Ne.symm h))).mpr (hAB i)
  have hy i : yes i ≤ 1 := by simp [yes]; split <;> norm_num
  have hq₁ : q ≤ 1 := (mean_mono hw hy).trans_eq hone
  have hR : |mean w r| ≤ q := (mean_abs hw r).trans (mean_mono hw hr)
  have hq₀ : 0 ≤ q := (abs_nonneg _).trans hR
  have hz : 1-q ≤ v := by
    rw [← hone, ← mean_sub]
    apply mean_mono hw
    intro i
    by_cases h : B i = 0
    · simp [h]
    · simpa [h] using (sq_nonneg (1-B i/m))
  have cond : |mean w r / q - mean w r| ≤ 1-q := by
    by_cases hq : q = 0
    · have he : mean w r = 0 := abs_nonpos_iff.mp (hq ▸ hR)
      simp [he,hq]
    · have hratio : |mean w r/q| ≤ 1 := by
        rw [abs_div,abs_of_nonneg hq₀]; exact (div_le_one₀ (lt_of_le_of_ne hq₀ (Ne.symm hq))).mpr hR
      rw [show mean w r / q - mean w r = mean w r / q * (1-q) by field_simp,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hq₁)]
      nlinarith [mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hq₁)]
  have relate i : r i * B i = A i := by
    by_cases h : B i = 0
    · have hA := hAB i; rw [h] at hA; simp [h, abs_nonpos_iff.mp hA]
    · exact div_mul_cancel₀ _ h
  have diff : mean w r - mean w A / m = mean w (fun i => r i*(1-B i/m)) := by
    simp only [mean, Finset.sum_div, mul_sub, mul_one, sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [← relate i]; ring
  let z := fun i => |1-B i/m|
  have bound : |mean w r - mean w A / m| ≤ Real.sqrt v := by
    rw [diff]
    apply (mean_abs hw _).trans
    apply le_trans (mean_mono hw (g := z) ?_)
    · apply Real.le_sqrt_of_sq_le
      have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) univ
        (f := w) (g := fun i => w i*(1-B i/m)^2) (r := fun i => w i*z i)
        (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
        (fun i _ => by dsimp [z]; rw [mul_pow, sq_abs]; ring_nf; rfl)
      have sw : ∑ i, w i = 1 := by simpa [mean] using hone
      simpa only [v,mean,sw,one_mul] using cs
    · intro i
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ((hr i).trans (hy i)) (abs_nonneg _)).trans_eq (one_mul _)
  exact (abs_sub_le (mean w r/q) (mean w r) (mean w A/m)).trans (add_le_add (cond.trans hz) bound)

end GraphRatio
end
end

section
open Finset
namespace GraphRatio

def words {α : Type*} [Fintype α] (q : List α → ℝ) : ℕ → List α → ℝ
  | 0, xs => q xs
  | r+1, xs => ∑ v, words q r (v::xs)

def grow (n : ℕ) (q : ℕ → List ℕ → ℝ) : ℕ → ℕ → List ℕ → ℝ
  | 0,k,xs => q k xs
  | r+1,k,xs => (∑ v ∈ range k, grow n q r k (v::xs)) +
      (n-k : ℕ) * grow n q r (k+1) (k::xs)

private lemma sum_classes {n k : ℕ} (φ : ℕ → Fin n)
    (inj : Set.InjOn φ (↑(range k))) (f : Fin n → ℝ) (c : ℝ)
    (h : ∀ v, v ∉ (range k).image φ → f v = c) :
    (∑ v, f v) = (∑ i ∈ range k, f (φ i)) + (n-k : ℕ)*c := by
  classical
  let s := (range k).image φ
  have hs : s.card = k := (Finset.card_image_of_injOn inj).trans (card_range _)
  rw [← Finset.sum_add_sum_compl s]
  congr 1
  · exact Finset.sum_image inj
  · calc
      _ = ∑ _v ∈ sᶜ, c := Finset.sum_congr rfl fun v hv => h v (mem_compl.mp hv)
      _ = _ := by simp [Finset.card_compl,hs]

theorem count_words {n : ℕ} (qV : List (Fin n) → ℝ) (q : ℕ → List ℕ → ℝ)
    (local_value : ∀ k xs (φ : ℕ → Fin n), Set.InjOn φ (↑(range k)) →
      (∀ i ∈ xs, i < k) → qV (xs.map φ) = q k xs) :
    ∀ fuel k xs (φ : ℕ → Fin n), Set.InjOn φ (↑(range k)) → (∀ i ∈ xs, i < k) →
      words qV fuel (xs.map φ) = grow n q fuel k xs := by
  classical
  intro fuel
  induction fuel with
  | zero => exact local_value
  | succ r ih =>
    intro k xs φ inj bound
    simp only [words, grow]
    let f := fun v => words qV r (v::xs.map φ)
    rw [sum_classes φ inj f (grow n q r (k+1) (k::xs)) ?_]
    · congr 1; apply Finset.sum_congr rfl
      intro j hj
      have hxs : ∀ i ∈ j::xs, i < k := by
        intro i hi; rcases List.mem_cons.mp hi with rfl|hi
        · exact mem_range.mp hj
        · exact bound i hi
      simpa only [f,List.map_cons] using ih k (j::xs) φ inj hxs
    · intro v hv
      let ψ := Function.update φ k v
      have ext_on (a : ℕ) (ha : a < k) : ψ a = φ a := Function.update_of_ne (by omega) _ _
      have fresh : ψ k = v := Function.update_self ..
      have inj' : Set.InjOn ψ (↑(range (k+1))) := by
        intro a ha b hb hab
        have h₁ : a < k+1 := mem_range.mp ha
        have h₂ : b < k+1 := mem_range.mp hb
        by_cases h₃ : a = k <;> by_cases h₄ : b = k
        · omega
        · subst a; rw [fresh,ext_on b (by omega)] at hab
          exact (hv (mem_image.mpr ⟨b,mem_range.mpr (by omega),hab.symm⟩)).elim
        · subst b; rw [fresh,ext_on a (by omega)] at hab
          exact (hv (mem_image.mpr ⟨a,mem_range.mpr (by omega),hab⟩)).elim
        · rw [ext_on a (by omega),ext_on b (by omega)] at hab
          exact inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hab
      have he : xs.map ψ = xs.map φ := List.map_congr_left fun a ha => ext_on a (bound a ha)
      have hxs : ∀ i ∈ k::xs, i < k+1 := by
        intro i hi; rcases List.mem_cons.mp hi with rfl|hi <;> first | omega | exact Nat.lt_succ_of_lt (bound i hi)
      simpa [f, List.map_cons, fresh,he] using ih (k+1) (k::xs) ψ inj' hxs

end GraphRatio
end

section
open Finset
namespace GraphRatio

/-- Sum over equality patterns with exactly `v` final vertex classes. -/
def profile {R : Type*} [AddCommMonoid R] (v : ℕ) (q : List ℕ → R) : ℕ → ℕ → List ℕ → R
  | 0,k,xs => if k=v then q xs else 0
  | r+1,k,xs => if v < k ∨ k+(r+1) < v then 0 else
      (∑ j ∈ range k, profile v q r k (j::xs)) + profile v q r (k+1) (k::xs)

lemma profile_out {R : Type*} [AddCommMonoid R] {v k r : ℕ} (q : List ℕ → R)
    (xs : List ℕ) (h : v < k ∨ k+r < v) : profile v q r k xs = 0 := by
  cases r with
  | zero => simp [profile,show k ≠ v by omega]
  | succ r => simp [profile,h]

theorem grow_exact (n v : ℕ) (q : List ℕ → ℝ) : ∀ r k xs, k+r ≤ n →
    grow n (fun a ys => if a=v then q ys else 0) r k xs =
      (n-k).descFactorial (v-k) * profile v q r k xs := by
  intro r
  induction r with
  | zero =>
    intro k xs _; by_cases h : k=v
    · simp [grow,profile,h]
    · simp [grow,profile,h]
  | succ r ih =>
    intro k xs hn
    rw [grow,profile]
    simp only [ih _ _ (show k+r ≤ n by omega), ih _ _ (show k+1+r ≤ n by omega)]
    by_cases out : v < k ∨ k+(r+1) < v
    · have h₁ : v < k ∨ k+r < v := by omega
      have h₂ : v < k+1 ∨ k+1+r < v := by omega
      simp [out,fun ys => profile_out q ys h₁,fun ys => profile_out q ys h₂]
    · rw [if_neg out, mul_add, Finset.mul_sum]
      congr 1
      by_cases eq : v = k
      · have h : v < k+1 ∨ k+1+r < v := by omega
        rw [profile_out q _ h]; simp
      · have hf : (n-k).descFactorial (v-k) = (n-k)*(n-(k+1)).descFactorial (v-(k+1)) := by
          have h := Nat.succ_descFactorial_succ (n-(k+1)) (v-(k+1))
          simpa only [show (n-(k+1))+1=n-k by omega, show (v-(k+1))+1=v-k by omega] using h
        rw [hf, Nat.cast_mul]; ring

private lemma grow_sum {ι : Type*} (s : Finset ι) (n : ℕ) (q : ι → ℕ → List ℕ → ℝ) :
    ∀ r k xs, grow n (fun a ys => ∑ i ∈ s, q i a ys) r k xs =
      ∑ i ∈ s, grow n (q i) r k xs := by
  intro r; induction r with
  | zero => simp [grow]
  | succ r ih =>
    intro k xs; simp only [grow,ih,Finset.mul_sum,Finset.sum_add_distrib]
    rw [Finset.sum_comm]

private lemma grow_congr_bdd {n max : ℕ} (f g : ℕ → List ℕ → ℝ)
    (h : ∀ k ≤ max, ∀ xs, f k xs = g k xs) : ∀ r k xs, k+r ≤ max →
    grow n f r k xs = grow n g r k xs := by
  intro r; induction r with
  | zero => intro k xs hk; exact h _ (by omega) _
  | succ r ih => intro k xs hk; simp only [grow,ih k _ (by omega),ih (k+1) _ (by omega)]

theorem grow_profile (n m : ℕ) (q : List ℕ → ℝ) (hn : m ≤ n) :
    grow n (fun _ ys => q ys) m 0 [] =
      ∑ v ∈ range (m+1), n.descFactorial v * profile v q m 0 [] := by
  have eq := grow_congr_bdd (n:=n) (max:=m) (fun _ ys => q ys)
    (fun a ys => ∑ v ∈ range (m+1), if a=v then q ys else 0)
    (fun k hk xs => by simp [Finset.sum_ite_eq, Nat.lt_succ_of_le hk]) m 0 [] (by omega)
  rw [eq,grow_sum]
  apply Finset.sum_congr rfl; intro v _
  simpa using grow_exact n v q m 0 [] (by omega)

theorem profile_evaluate (v : ℕ) {ι : Type*} (s : Finset ι) (q : ι → List ℕ → ℤ) (a : ι → ℝ) :
    ∀ r k xs, profile v (fun ys => ∑ i ∈ s, (q i ys : ℝ)*a i) r k xs =
      ∑ i ∈ s, ((profile (R := ℤ) v (q i) r k xs : ℤ) : ℝ)*a i := by
  intro r; induction r with
  | zero => intro k xs; by_cases h : k=v <;> simp [profile,h]
  | succ r ih =>
    intro k xs; by_cases h : v < k ∨ k+(r+1) < v
    · simp [profile,h]
    · simp only [profile,if_neg h,ih,Int.cast_add,Int.cast_sum,add_mul,
        Finset.sum_add_distrib,Finset.sum_mul]
      rw [Finset.sum_comm]

end GraphRatio
end

section
open Finset SimpleGraph OMA.S_mo_182290
namespace GraphRatio

abbrev Pattern := List (ℕ × ℕ)

def links {α : Type*} (pat : Pattern) (xs : List α) : List (α × α) :=
  pat.filterMap fun ij => (xs[ij.1]?).bind fun x => (xs[ij.2]?).map fun y => (x,y)

def footprint {α : Type*} [DecidableEq α] (es : List (α × α)) : Finset (Sym2 α) :=
  (es.map fun xy => s(xy.1,xy.2)).toFinset

def tag {α : Type*} [DecidableEq α] (es : List (α × α)) (e : ℕ) : ℤ :=
  if (∀ xy ∈ es, xy.1 ≠ xy.2) ∧ (footprint es).card = e then 1 else 0

open scoped Classical in
noncomputable def required {n : ℕ} (G : Graph n) (es : List (Fin n × Fin n)) : ℝ :=
  if ∀ xy ∈ es, G.Adj xy.1 xy.2 then 1 else 0

theorem required_append {n : ℕ} (G : Graph n) (es fs : List (Fin n × Fin n)) :
    required G (es++fs) = required G es * required G fs := by
  classical
  simp only [required,List.forall_mem_append]; split_ifs <;> simp_all

private lemma mem_footprint {α : Type*} [DecidableEq α] {z : Sym2 α} {es : List (α × α)} :
    z ∈ footprint es ↔ ∃ xy ∈ es, s(xy.1,xy.2) = z := by simp [footprint]

theorem expected_tag {n m : ℕ} (p : ℝ) (es : List (Fin n × Fin n)) (h : es.length ≤ m) :
    expected n p (fun G => required G es) = ∑ e ∈ range (m+1), (tag es e : ℝ)*p^e := by
  classical
  by_cases good : ∀ xy ∈ es, xy.1 ≠ xy.2
  · have sub : footprint es ⊆ edges (⊤ : Graph n) := by
      intro z hz; obtain ⟨xy,hxy,rfl⟩ := mem_footprint.mp hz
      exact in_edges.mpr ((mem_edgeSet _).mpr (good xy hxy))
    have iff (G : Graph n) : (∀ xy ∈ es, G.Adj xy.1 xy.2) ↔ footprint es ⊆ edges G := by
      constructor
      · intro H z hz; obtain ⟨xy,hxy,rfl⟩ := mem_footprint.mp hz
        exact in_edges.mpr ((mem_edgeSet _).mpr (H xy hxy))
      · intro H xy hxy
        exact (mem_edgeSet _).mp (in_edges.mp (H (mem_footprint.mpr ⟨xy,hxy,rfl⟩)))
    have eq (G : Graph n) : required G es = if footprint es ⊆ edges G then 1 else 0 := by
      simp only [required,iff G]
    simp_rw [eq]
    rw [expected_required p _ sub]
    have le : (footprint es).card ≤ m :=
      (List.toFinset_card_le _).trans (by simpa using h)
    rw [Finset.sum_eq_single (footprint es).card]
    · rw [tag, if_pos ⟨good,rfl⟩]; simp
    · intro e _ he
      rw [tag,if_neg (fun h => he h.2.symm)]; simp
    · intro hm; exact (hm (mem_range.mpr (by omega))).elim
  · have eq (G : Graph n) : required G es = 0 := by
      apply if_neg; intro H; exact good fun xy hxy => (H xy hxy).ne
    simp only [tag,good,false_and,if_false]; simp [expected,eq]

lemma links_map {α β : Type*} (f : α → β) (pat : Pattern) (xs : List α) :
    links pat (xs.map f) = (links pat xs).map (Prod.map f f) := by
  induction pat with
  | nil => rfl
  | cons ij rest ih =>
    simp only [links,List.filterMap_cons,List.getElem?_map] at *
    cases h₁ : xs[ij.1]? <;> cases h₂ : xs[ij.2]? <;> simp_all [Prod.map]

lemma links_bounded {k : ℕ} {xs : List ℕ} (pat : Pattern) (hxs : ∀ i ∈ xs, i < k) :
    ∀ xy ∈ links pat xs, xy.1 < k ∧ xy.2 < k := by
  intro xy hxy
  obtain ⟨ij,_,h⟩ := List.mem_filterMap.mp hxy
  cases h₁ : xs[ij.1]? with
  | none => simp [h₁] at h
  | some a =>
    cases h₂ : xs[ij.2]? with
    | none => simp [h₁,h₂] at h
    | some b =>
      simp [h₁,h₂] at h
      subst xy
      exact ⟨hxs _ (List.mem_of_getElem? h₁), hxs _ (List.mem_of_getElem? h₂)⟩

theorem tag_rename {α : Type*} [DecidableEq α] {k : ℕ} (φ : ℕ → α)
    (inj : Set.InjOn φ (↑(range k))) (es : List (ℕ × ℕ))
    (bound : ∀ xy ∈ es, xy.1 < k ∧ xy.2 < k) (e : ℕ) :
    tag (es.map (Prod.map φ φ)) e = tag es e := by
  have peq {x y : ℕ} (hx : x<k) (hy : y<k) : φ x = φ y ↔ x=y :=
    ⟨fun h => inj (mem_range.mpr hx) (mem_range.mpr hy) h, congrArg φ⟩
  have ok : (∀ xy ∈ es.map (Prod.map φ φ), xy.1 ≠ xy.2) ↔ ∀ xy ∈ es, xy.1 ≠ xy.2 := by
    simp only [List.forall_mem_map,Prod.map_fst,Prod.map_snd]
    exact forall_congr' fun xy => forall_congr' fun hxy => not_congr (peq (bound xy hxy).1 (bound xy hxy).2)
  have image_eq : footprint (es.map (Prod.map φ φ)) = (footprint es).image (Sym2.map φ) := by
    ext z; simp [footprint,Sym2.map_mk]
  have inject : Set.InjOn (Sym2.map φ) (↑(footprint es)) := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_footprint.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_footprint.mp hb
    have bx := bound x hx; have by' := bound y hy
    simp only [Sym2.map_mk, Sym2.eq_iff] at hab ⊢
    simpa only [peq bx.1 by'.1,peq bx.2 by'.2,peq bx.1 by'.2,peq bx.2 by'.1] using hab
  simp only [tag,ok,image_eq,Finset.card_image_of_injOn inject]

end GraphRatio
end

section
open Finset
namespace GraphRatio

lemma words_congr_len {α : Type*} [Fintype α] {q g : List α → ℝ} : ∀ r xs,
    (∀ ys, ys.length = xs.length + r → q ys = g ys) → words q r xs = words g r xs := by
  intro r; induction r with
  | zero => intro xs h; exact h xs (by simp)
  | succ r ih =>
    intro xs h; apply Finset.sum_congr rfl; intro i _
    apply ih; intro ys hy; apply h ys; simp at hy; omega

lemma words_sub {α : Type*} [Fintype α] (f g : List α → ℝ) : ∀ r xs,
    words (fun ys => f ys - g ys) r xs = words f r xs - words g r xs := by
  intro r; induction r with
  | zero => simp [words]
  | succ r ih => simp [words,ih,Finset.sum_sub_distrib]

lemma words_mul_right {α : Type*} [Fintype α] (f : List α → ℝ) (a : ℝ) : ∀ r xs,
    words (fun ys => f ys * a) r xs = words f r xs * a := by
  intro r; induction r with
  | zero => simp [words]
  | succ r ih => simp [words,ih,Finset.sum_mul]

lemma words_add_depth {α : Type*} [Fintype α] (f : List α → ℝ) (k : ℕ) : ∀ l xs,
    words f (k+l) xs = words (fun ys => words f k ys) l xs := by
  intro l; induction l with
  | zero => simp [words]
  | succ l ih => intro xs; exact Finset.sum_congr rfl (fun v _ => ih (v::xs))

lemma words_append {α : Type*} [Fintype α] (f : List α → ℝ) (zs : List α) : ∀ k xs,
    words f k (xs++zs) = words (fun ys => f (ys++zs)) k xs := by
  intro k; induction k with
  | zero => simp [words]
  | succ k ih => intro xs; simp only [words, ← List.cons_append, ih]

theorem words_product {α : Type*} [Fintype α] (f g : List α → ℝ) (k l : ℕ) :
    words (fun ys => f (ys.take k) * g (ys.drop k)) (k+l) [] = words f k [] * words g l [] := by
  rw [words_add_depth]
  have inner (xs : List α) : words (fun ys => f (ys.take k) * g (ys.drop k)) k xs =
      g xs * words f k [] := by
    rw [show xs = []++xs from rfl, words_append]
    calc
      _ = words (fun ys => f ys * g xs) k [] := by
        apply words_congr_len; intro ys h; simp only [List.length_nil,zero_add] at h
        simp [← h]
      _ = _ := by rw [words_mul_right,mul_comm]; simp
  simp_rw [inner]; rw [words_mul_right,mul_comm]

end GraphRatio
end

section
open Finset OMA.S_mo_182290
open scoped Classical
namespace GraphRatio

def star : Pattern := [(5,4),(5,3),(5,2),(1,0)]
def forks : Pattern := [(5,4),(5,3),(2,1),(2,0)]

noncomputable def adjacency {n : ℕ} (G : Graph n) (i j : Fin n) : ℝ := if G.Adj i j then 1 else 0

private lemma entry_sum {n : ℕ} (G : Graph n) (i : Fin n) : (∑ j, adjacency G i j) = degree G i := by
  classical
  unfold adjacency
  rw [← Finset.sum_filter]
  have eq : (univ.filter fun j => G.Adj i j) = G.neighborFinset i := by ext; simp
  simp [eq,degree]

private lemma required_cons {n : ℕ} (G : Graph n) (a b : Fin n) (es : List (Fin n × Fin n)) :
    required G ((a,b)::es) = adjacency G a b * required G es := by
  classical
  simp only [required,adjacency,List.forall_mem_cons]; split_ifs <;> simp_all

private lemma required_nil {n : ℕ} (G : Graph n) : required G [] = 1 := by simp [required]

noncomputable def sampleB {n : ℕ} (G : Graph n) (xs : List (Fin n)) : ℝ :=
  required G (links star xs) - required G (links forks xs)

theorem denominator_words {n : ℕ} (G : Graph n) : denominator G = words (sampleB G) 6 [] := by
  classical
  have pos (a b c d e f : Fin n) : required G (links star [f,e,d,c,b,a]) =
      adjacency G a b*(adjacency G a c*(adjacency G a d*adjacency G e f)) := by
    simp [links,star,required_cons,required_nil]
  have neg (a b c d e f : Fin n) : required G (links forks [f,e,d,c,b,a]) =
      adjacency G a b*(adjacency G a c*(adjacency G d e*adjacency G d f)) := by
    simp [links,forks,required_cons,required_nil]
  unfold sampleB
  rw [words_sub]
  simp only [words,pos,neg, ← Finset.mul_sum,entry_sum, ← Finset.sum_mul]
  unfold denominator
  ring_nf
  simp only [← Finset.mul_sum, sq]

theorem denominator_sq_words {n : ℕ} (G : Graph n) : (denominator G)^2 =
    words (fun ys => sampleB G (ys.take 6) * sampleB G (ys.drop 6)) 12 [] := by
  rw [words_product (sampleB G) (sampleB G) 6 6, ← denominator_words,sq]

end GraphRatio
end

section
open Finset
namespace GraphRatio

def first {α : Type*} [DecidableEq α] (e : ℕ) (xs : List α) : ℤ :=
  tag (links star xs) e - tag (links forks xs) e

def together {α : Type*} (a b : Pattern) (xs : List α) : List (α × α) :=
  links a (xs.take 6) ++ links b (xs.drop 6)

def second {α : Type*} [DecidableEq α] (e : ℕ) (xs : List α) : ℤ :=
  tag (together star star xs) e - tag (together star forks xs) e -
    tag (together forks star xs) e + tag (together forks forks xs) e

lemma first_map {α : Type*} [DecidableEq α] {k : ℕ} (φ : ℕ → α) (inj : Set.InjOn φ (↑(range k)))
    (xs : List ℕ) (bound : ∀ i ∈ xs, i < k) (e : ℕ) : first e (xs.map φ) = first e xs := by
  simp only [first,links_map,tag_rename φ inj _ (links_bounded _ bound)]

lemma second_map {α : Type*} [DecidableEq α] {k : ℕ} (φ : ℕ → α) (inj : Set.InjOn φ (↑(range k)))
    (xs : List ℕ) (bound : ∀ i ∈ xs, i < k) (e : ℕ) : second e (xs.map φ) = second e xs := by
  have eq (a b : Pattern) : tag (together a b (xs.map φ)) e = tag (together a b xs) e := by
    have h : ∀ xy ∈ together a b xs, xy.1 < k ∧ xy.2 < k := by
      intro xy hxy; rcases List.mem_append.mp hxy with hl|hr
      · exact links_bounded a (fun i hi => bound i (List.mem_of_mem_take hi)) xy hl
      · exact links_bounded b (fun i hi => bound i (List.mem_of_mem_drop hi)) xy hr
    simpa only [together,← List.map_take,← List.map_drop,links_map,List.map_append] using
      tag_rename φ inj (together a b xs) h e
  simp only [second,eq]

def coefficient (r v m : ℕ) (q : ℕ → List ℕ → ℤ) (p : ℝ) : ℝ :=
  ∑ e ∈ range (m+1), ((profile (R := ℤ) v (q e) r 0 [] : ℤ) : ℝ) * p^e

end GraphRatio
end

section
namespace GraphRatio

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert_first : ∀ e : Fin 5,
    profile 6 (first (α:=ℕ) e.val) 6 0 [] = 0 ∧
    profile 5 (first (α:=ℕ) e.val) 6 0 [] = ([0,0,0,1,-1] : List ℤ)[e.val]! := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert_second : ∀ e : Fin 9,
    profile 12 (second (α:=ℕ) e.val) 12 0 [] = 0 ∧
    profile 11 (second (α:=ℕ) e.val) 12 0 [] = 0 ∧
    profile 10 (second (α:=ℕ) e.val) 12 0 [] = ([0,0,0,0,0,0,1,-2,1] : List ℤ)[e.val]! := by decide +kernel

end GraphRatio
end

section
open Filter Finset
open scoped Topology
namespace GraphRatio

private theorem inverse_size : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem falling_normalized (k : ℕ) : Tendsto (fun n : ℕ => (n.descFactorial k : ℝ)/(n:ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a : Tendsto (fun n : ℕ => (1:ℝ) - (k:ℝ)*(n:ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (inverse_size.const_mul (k:ℝ))
    apply (show Tendsto (fun n : ℕ => (1 - (k:ℝ)*(n:ℝ)⁻¹) * ((n.descFactorial k : ℝ)/(n:ℝ)^k)) atTop (𝓝 1) by
      simpa using a.mul ih).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),pow_succ]
    field_simp

theorem falling_lower {k d : ℕ} (hk : k<d) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ)/(n:ℝ)^d) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^(d-k)) atTop (𝓝 0) := by
    simpa [zero_pow (show d-k ≠ 0 by omega)] using inverse_size.pow (d-k)
  apply (show Tendsto (fun n : ℕ => ((n.descFactorial k : ℝ)/(n:ℝ)^k)*((n:ℝ)⁻¹)^(d-k)) atTop (𝓝 0) by
    simpa using (falling_normalized k).mul a).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  conv_rhs => rw [show d=k+(d-k) by omega, pow_add]
  rw [inv_pow]; ring

theorem top_coefficient {m d : ℕ} (hd : d ≤ m) (c : ℕ → ℝ)
    (vanish : ∀ j ∈ range (m+1), d < j → c j = 0) :
    Tendsto (fun n : ℕ => (∑ j ∈ range (m+1), (n.descFactorial j:ℝ)*c j)/(n:ℝ)^d)
      atTop (𝓝 (c d)) := by
  have term (j : ℕ) (hj : j∈range (m+1)) :
      Tendsto (fun n : ℕ => ((n.descFactorial j:ℝ)/(n:ℝ)^d)*c j) atTop (𝓝 (if j=d then c d else 0)) := by
    rcases lt_trichotomy j d with h|rfl|h
    · simpa [h.ne] using (falling_lower h).mul_const (c j)
    · simpa using (falling_normalized j).mul_const (c j)
    · simp [vanish j hj h, h.ne']
  have H := tendsto_finsetSum (range (m+1)) term
  simp only [Finset.sum_ite_eq',mem_range.mpr (by omega : d < m+1),if_true] at H
  apply H.congr; intro n
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring

end GraphRatio
end

section
open Finset Filter OMA.S_mo_182290
open scoped Topology Classical
namespace GraphRatio

private lemma centered_second {n : ℕ} (p m : ℝ) (hm : m ≠ 0) (h : expected n p denominator = m) :
    expected n p (fun G => (1-denominator G/m)^2) =
      expected n p (fun G => (denominator G)^2)/m^2 - 1 := by
  have one := expected_one n p
  have point (G : Graph n) : weight p G * (1-denominator G/m)^2 =
      weight p G + (weight p G * (denominator G)^2) / m^2 - 2 * (weight p G * denominator G) / m := by ring
  simp only [expected,point,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at *
  simp only [mul_one] at one
  rw [one,h]; field_simp; ring

theorem from_moments (p c : ℝ) (hp : 0 < p) (hp' : p < 1) (hc : 0 < c)
    (h₁ : Tendsto (fun n : ℕ => expected n p denominator / (n:ℝ)^5) atTop (𝓝 c))
    (h₂ : Tendsto (fun n : ℕ => expected n p (fun G => (denominator G)^2) / (n:ℝ)^10) atTop (𝓝 (c^2))) :
    Tendsto (fun n : ℕ => conditionalRatio n p - expected n p numerator / expected n p denominator) atTop (𝓝 0) := by
  let m (n : ℕ) := expected n p denominator
  let v (n : ℕ) := expected n p (fun G => (1-denominator G/m n)^2)
  have pos : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [h₁.eventually (Ioi_mem_nhds hc),eventually_ge_atTop 1] with n hn hn'
    exact (div_pos_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr (show 0<n by omega)) _)).mp hn
  have hq := h₂.div (h₁.pow 2) (pow_ne_zero 2 hc.ne')
  have hv : Tendsto v atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ => (expected n p (fun G => (denominator G)^2)/(n:ℝ)^10) /
      (expected n p denominator/(n:ℝ)^5)^2 - 1) atTop (𝓝 0) by
      simpa [hc.ne'] using hq.sub (tendsto_const_nhds (x := (1:ℝ)))).congr'
    filter_upwards [pos,eventually_ge_atTop 1] with n hn hn'
    have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change _ = expected n p (fun G => (1-denominator G/m n)^2)
    rw [centered_second p (m n) hn.ne' rfl]
    dsimp only [m]; field_simp
  have hs : Tendsto (fun n => v n + Real.sqrt (v n)) atTop (𝓝 0) := by
    simpa using hv.add (Real.continuous_sqrt.continuousAt.tendsto.comp hv)
  apply (tendsto_zero_iff_norm_tendsto_zero).mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ hs
  intro n
  have hw (G : Graph n) : 0 ≤ weight p G := by unfold weight; positivity
  have h := conditional_gap (weight p) (@numerator n) (@denominator n) hw (expected_one n p)
    graph_correlation (m n)
  have eq (G : Graph n) : (if denominator G ≠ 0 then numerator G/denominator G else 0) =
      numerator G/denominator G := by split_ifs with h <;> simp_all
  simpa only [Real.norm_eq_abs,conditionalRatio,eq,v,m,mean,expected] using h

end GraphRatio
end

section
open Finset OMA.S_mo_182290
open scoped Classical
namespace GraphRatio

lemma expected_sub {n : ℕ} (p : ℝ) (f g : Graph n → ℝ) :
    expected n p (fun G => f G - g G) = expected n p f - expected n p g := by
  simp [expected,mul_sub,sum_sub_distrib]

lemma expected_add {n : ℕ} (p : ℝ) (f g : Graph n → ℝ) :
    expected n p (fun G => f G + g G) = expected n p f + expected n p g := by
  simp [expected,mul_add,sum_add_distrib]

private lemma exchange_words {n : ℕ} (p : ℝ) (f : Graph n → List (Fin n) → ℝ) : ∀ r xs,
    expected n p (fun G => words (f G) r xs) = words (fun ys => expected n p (fun G => f G ys)) r xs := by
  intro r; induction r with
  | zero => simp [words]
  | succ r ih =>
    intro xs; rw [words]
    simp only [words, expected, Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; exact ih (i::xs)

private lemma expansion {n r m : ℕ} (hn : r ≤ n) (hn' : 0 < n) (p : ℝ)
    (f : Graph n → List (Fin n) → ℝ) (q : ℕ → List ℕ → ℤ)
    (local_value : ∀ k xs (φ : ℕ → Fin n), Set.InjOn φ (↑(range k)) → (∀ i ∈ xs, i<k) →
      expected n p (fun G => f G (xs.map φ)) = ∑ e ∈ range (m+1), (q e xs : ℝ)*p^e) :
    expected n p (fun G => words (f G) r []) = ∑ v ∈ range (r+1), (n.descFactorial v : ℝ)*coefficient r v m q p := by
  rw [exchange_words]
  have eq := count_words (fun ys => expected n p fun G => f G ys)
    (fun _ ys => ∑ e ∈ range (m+1), (q e ys : ℝ)*p^e) local_value r 0 [] (fun _ => ⟨0,hn'⟩)
    (by simp) (by simp)
  rw [List.map_nil] at eq
  rw [eq, grow_profile n r _ hn]
  simp only [profile_evaluate,coefficient]

private lemma links_le {α : Type*} (pat : Pattern) (xs : List α) : (links pat xs).length ≤ pat.length :=
  List.length_filterMap_le ..

theorem first_expansion {n : ℕ} (hn : 6 ≤ n) (p : ℝ) :
    expected n p denominator = ∑ v ∈ range 7, (n.descFactorial v : ℝ)*coefficient 6 v 4 first p := by
  simp_rw [show @denominator n = fun G => words (sampleB G) 6 [] from funext denominator_words]
  apply expansion hn (by omega)
  intro k xs φ inj bound
  simp only [sampleB,expected_sub,expected_tag p _ (links_le star (xs.map φ)),
    expected_tag p _ (links_le forks (xs.map φ))]
  change (∑ e ∈ range 5, _) - (∑ e ∈ range 5, _) = _
  rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _
  rw [← first_map φ inj xs bound e]; simp [first,sub_mul]

theorem second_expansion {n : ℕ} (hn : 12 ≤ n) (p : ℝ) :
    expected n p (fun G => (denominator G)^2) =
      ∑ v ∈ range 13, (n.descFactorial v : ℝ)*coefficient 12 v 8 second p := by
  simp_rw [denominator_sq_words]
  apply expansion hn (by omega)
  intro k xs φ inj bound
  let ys := xs.map φ
  have len (a b : Pattern) (ha : a.length = 4) (hb : b.length = 4) : (together a b ys).length ≤ 8 := by
    have h₁ := links_le a (ys.take 6); have h₂ := links_le b (ys.drop 6)
    simp only [together,List.length_append]; omega
  have mul (G : Graph n) : sampleB G (ys.take 6) * sampleB G (ys.drop 6) =
      required G (together star star ys) - required G (together star forks ys) -
      required G (together forks star ys) + required G (together forks forks ys) := by
    simp only [sampleB,together,required_append]; ring
  change expected n p (fun G => sampleB G (ys.take 6)*sampleB G (ys.drop 6)) = _
  simp_rw [mul]; rw [expected_add,expected_sub,expected_sub]
  rw [expected_tag p _ (len star star rfl rfl),expected_tag p _ (len star forks rfl rfl),
    expected_tag p _ (len forks star rfl rfl),expected_tag p _ (len forks forks rfl rfl),
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _; rw [← second_map φ inj xs bound e]
  simp [second,ys,sub_mul,add_mul]

end GraphRatio
end

section
open Finset Filter OMA.S_mo_182290
open scoped Topology
namespace GraphRatio

private lemma top_first (p : ℝ) : coefficient 6 6 4 first p = 0 ∧
    coefficient 6 5 4 first p = p^3*(1-p) := by
  constructor
  · apply Finset.sum_eq_zero; intro e he
    rw [(cert_first ⟨e,mem_range.mp he⟩).1]; simp
  · calc
      _ = ∑ e ∈ range 5, ((([0,0,0,1,-1] : List ℤ)[e]! : ℤ) : ℝ)*p^e := by
        apply Finset.sum_congr rfl; intro e he; rw [(cert_first ⟨e,mem_range.mp he⟩).2]
      _ = _ := by norm_num [Finset.sum_range_succ]; ring

private lemma top_second (p : ℝ) : coefficient 12 12 8 second p = 0 ∧
    coefficient 12 11 8 second p = 0 ∧ coefficient 12 10 8 second p = (p^3*(1-p))^2 := by
  refine ⟨?_,?_,?_⟩
  · apply Finset.sum_eq_zero; intro e he; rw [(cert_second ⟨e,mem_range.mp he⟩).1]; simp
  · apply Finset.sum_eq_zero; intro e he; rw [(cert_second ⟨e,mem_range.mp he⟩).2.1]; simp
  · calc
      _ = ∑ e ∈ range 9, ((([0,0,0,0,0,0,1,-2,1] : List ℤ)[e]! : ℤ) : ℝ)*p^e := by
        apply Finset.sum_congr rfl; intro e he; rw [(cert_second ⟨e,mem_range.mp he⟩).2.2]
      _ = _ := by norm_num [Finset.sum_range_succ]; ring

end GraphRatio

open GraphRatio

theorem OMA.solution : type_of% @OMA.S_mo_182290.main := by
  intro p hp hp'
  apply from_moments p (p^3*(1-p)) hp hp' (by positivity)
  · have lim := top_coefficient (m:=6) (d:=5) (by decide) (fun i => coefficient 6 i 4 first p)
      (fun j hj hgt => by
        have hb := mem_range.mp hj
        have hj6 : j=6 := by omega
        rw [hj6]; exact (GraphRatio.top_first p).1)
    rw [(GraphRatio.top_first p).2] at lim
    apply lim.congr'; filter_upwards [eventually_ge_atTop 6] with n hn; rw [first_expansion hn]
  · have lim := top_coefficient (m:=12) (d:=10) (by decide) (fun i => coefficient 12 i 8 second p)
      (fun j hj hgt => by
        have := mem_range.mp hj
        rcases (by omega : j=11 ∨ j=12) with rfl|rfl
        · exact (GraphRatio.top_second p).2.1
        · exact (GraphRatio.top_second p).1)
    rw [(GraphRatio.top_second p).2.2] at lim
    apply lim.congr'; filter_upwards [eventually_ge_atTop 12] with n hn; rw [second_expansion hn]
end
