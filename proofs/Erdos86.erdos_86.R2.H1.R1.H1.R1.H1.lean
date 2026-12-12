import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1_H1_R1


open scoped BigOperators

private theorem sum_choose_card_inter_powersetCard {n k j : ℕ}
    (A : Finset (Fin n)) (hjk : j ≤ k) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S ∩ A).card.choose j) =
      A.card.choose j * (n - j).choose (k - j) := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have hfilter (S : Finset (Fin n)) :
      (A.powersetCard j).filter (· ⊆ S) = (S ∩ A).powersetCard j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  change (∑ S ∈ U.powersetCard k, (S ∩ A).card.choose j) = _
  calc
    (∑ S ∈ U.powersetCard k, (S ∩ A).card.choose j) =
        ∑ S ∈ U.powersetCard k, ∑ T ∈ A.powersetCard j, if T ⊆ S then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.card_powersetCard, ← hfilter, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ T ∈ A.powersetCard j, ∑ S ∈ U.powersetCard k, if T ⊆ S then 1 else 0 :=
      Finset.sum_comm
    _ = (A.powersetCard j).card * (n - j).choose (k - j) := by
      apply Finset.sum_const_nat
      intro T hT
      have hcard := (Finset.mem_powersetCard.mp hT).2
      have hTU : T ⊆ U := Finset.subset_univ T
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        Finset.card_filter_powersetCard_subset T U k hTU (hcard ▸ hjk), hcard]
      simp [U]
    _ = _ := by rw [Finset.card_powersetCard]

/-- The first moment of the intersection size over the `k`-element subsets of `Fin n`. -/
theorem sum_card_inter_powersetCard {n k : ℕ} (A : Finset (Fin n))
    (hk : 2 ≤ k) (_hkn : k ≤ n) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S ∩ A).card) =
      A.card * (n - 1).choose (k - 1) := by
  simpa only [Nat.choose_one_right] using
    (sum_choose_card_inter_powersetCard A (j := 1) (k := k) (by omega))

/-- The second factorial moment of the intersection size over the `k`-element subsets of `Fin n`. -/
theorem sum_card_inter_mul_pred_powersetCard {n k : ℕ} (A : Finset (Fin n))
    (hk : 2 ≤ k) (_hkn : k ≤ n) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S ∩ A).card * ((S ∩ A).card - 1)) =
      A.card * (A.card - 1) * (n - 2).choose (k - 2) := by
  have hdouble (m : ℕ) : m.choose 2 * 2 = m * (m - 1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq m 1
  simp_rw [← hdouble, ← Finset.sum_mul]
  rw [sum_choose_card_inter_powersetCard A hk]
  ac_rfl

/-! First and centered second moments when k of n directions are sampled without replacement. -/
namespace CubeRestrict
open Finset

theorem first_scale {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n * (n-1).choose (k-1) = n.choose k * k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using Nat.add_one_mul_choose_eq n k

theorem sampled {ι : Type*} (s : Finset ι) (X : ι → ℝ) (a n k p : ℝ)
    (hn : 1 < n) (hk : 0 < k)
    (h1 : ∑ i ∈ s, X i = s.card * k * a / n)
    (h2 : ∑ i ∈ s, X i * (X i - 1) = s.card * k * (k-1) * a * (a-1) / (n*(n-1))) :
    (∑ i ∈ s, (X i / k - p)^2) = s.card * ((a/n - p)^2 +
      (a/n) * (1-a/n) * (n-k) / (k*(n-1))) := by
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n-1 ≠ 0 := by linarith
  calc
    _ = ∑ i ∈ s, (X i*(X i-1) / k^2 + X i*((1/k^2)-2*p/k) + p^2) := by
      apply sum_congr rfl; intro i _; field_simp; ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_div, ← sum_mul, h1,h2,sum_const,nsmul_eq_mul]
      field_simp; ring

end CubeRestrict

/-! A lower bound for the best local density minus squared degree fluctuation. -/
namespace CubeRestrict
open Finset

noncomputable def avg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ s, f i) / s.card

theorem avg_sub {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    avg s (fun i => f i-g i) = avg s f - avg s g := by simp [avg,sum_sub_distrib,sub_div]

theorem avg_comm {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    avg s (fun i => avg t (f i)) = avg t (fun j => avg s (fun i => f i j)) := by
  simp only [avg, ← sum_div]; rw [Finset.sum_comm]; ring

theorem avg_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    avg s f ≤ avg s g := by exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    avg s (fun i => f i+c) = avg s f+c := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp only [avg, sum_add_distrib, sum_const,nsmul_eq_mul]; field_simp

theorem exists_ge_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ∃ i ∈ s, avg s f ≤ f i := by
  obtain ⟨i,hi,hm⟩ := s.exists_max_image f hs
  refine ⟨i,hi, (div_le_iff₀ (by exact_mod_cast hs.card_pos : (0:ℝ)<s.card)).2 ?_⟩
  simpa [mul_comm] using sum_le_sum (fun j (hj : j ∈ s) => hm j hj)

theorem center_improves {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (p : ℝ) :
    avg s (fun i => (f i - avg s f)^2) ≤ avg s (fun i => (f i-p)^2) := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have expand (c : ℝ) : avg s (fun i => (f i-c)^2) = avg s (fun i => (f i)^2) - 2 * avg s f * c + c^2 := by
    simp only [avg, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,nsmul_eq_mul]
    field_simp
  rw [expand,expand]; nlinarith [sq_nonneg (avg s f-p)]

end CubeRestrict

namespace CubeRestrict
open Finset

noncomputable def directions (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k
noncomputable def propIn {n : ℕ} (k : ℕ) (S A : Finset (Fin n)) : ℝ := (S ∩ A).card / (k : ℝ)

private lemma falling (u : ℕ) : ((u * (u-1) : ℕ) : ℝ) = (u:ℝ)*(u-1) := by
  cases u <;> simp [Nat.cast_succ]

theorem uniform_moments {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (A : Finset (Fin n)) (p : ℝ) :
    avg (directions n k) (fun S => propIn k S A) = A.card / (n:ℝ) ∧
    avg (directions n k) (fun S => (propIn k S A-p)^2) = (A.card / (n:ℝ)-p)^2 +
      (A.card / (n:ℝ))*(1-A.card/(n:ℝ))*((n:ℝ)-k)/((k:ℝ)*(n-1)) := by
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hc : (directions n k).card = n.choose k := by simp [directions]
  have hc0 : (0:ℝ) < (directions n k).card := by rw [hc]; exact_mod_cast Nat.choose_pos hkn
  have s1 : (n:ℝ) * ((n-1).choose (k-1):ℝ) = (n.choose k:ℝ)*k := by exact_mod_cast first_scale (n:=n) (k:=k) (by omega) (by omega)
  have s2 : ((n:ℝ)-1) * ((n-2).choose (k-2):ℝ) = ((n-1).choose (k-1):ℝ)*((k:ℝ)-1) := by
    have h := first_scale (n:=n-1) (k:=k-1) (by omega) (by omega)
    have h' : ((n-1:ℕ):ℝ) * ((n-2).choose (k-2):ℝ) = ((n-1).choose (k-1):ℝ)*((k-1:ℕ):ℝ) := by exact_mod_cast h
    simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)] using h'
  let X (S : Finset (Fin n)) : ℝ := (S ∩ A).card
  have h1 : ∑ S ∈ directions n k, X S = (directions n k).card * (k:ℝ) * A.card / n := by
    have h : ∑ S ∈ directions n k, X S = (A.card:ℝ) * ((n-1).choose (k-1):ℝ) := by
      dsimp only [X,directions]; exact_mod_cast sum_card_inter_powersetCard A hk hkn
    rw [h,hc]; apply (eq_div_iff (by linarith : (n:ℝ) ≠ 0)).2; linear_combination (A.card:ℝ)*s1
  have h2 : ∑ S ∈ directions n k, X S*(X S-1) = (directions n k).card*(k:ℝ)*(k-1)*A.card*(A.card-1)/(n*(n-1)) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (sum_card_inter_mul_pred_powersetCard A hk hkn)
    push_cast only [Nat.cast_sum] at h
    simp only [Nat.cast_mul (A.card * (A.card-1)), falling] at h
    rw [show (∑ S ∈ directions n k, X S*(X S-1)) = _ from h, hc]
    apply (eq_div_iff (by positivity : (n:ℝ)*(n-1) ≠ 0)).2
    linear_combination (A.card:ℝ)*(A.card-1)*((k:ℝ)-1)*s1 + (A.card:ℝ)*(A.card-1)*n*s2
  constructor
  · change (∑ S ∈ directions n k, X S / k) / _ = _
    rw [← sum_div,h1]; field_simp
  · change (∑ S ∈ directions n k, (X S/k-p)^2) / _ = _
    rw [sampled _ X _ _ _ p hn hk0 h1 h2]; field_simp

end CubeRestrict

/-! A finite-population correction makes the score affine under coordinate restriction. -/
namespace CubeRestrict
open Finset

noncomputable def corrected (k r p : ℝ) :=
  (1+2*p+1/(k-1))*r - (k/(k-1))*r^2 - p^2

theorem corrected_eq (k r p : ℝ) (hk : 1 < k) :
    corrected k r p = r - (r-p)^2 + r*(1-r)/(k-1) := by
  unfold corrected; field_simp [show k-1 ≠ 0 by linarith]; ring

theorem exact_score {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (A : Finset (Fin n)) (p : ℝ) :
    avg (directions n k) (fun S => corrected k (propIn k S A) p) = corrected n (A.card/(n:ℝ)) p := by
  obtain ⟨m1,m2⟩ := uniform_moments hk hkn A 0
  simp only [sub_zero] at m2
  let s := directions n k
  have hs : s.Nonempty := Finset.card_pos.mp (by simpa [s,directions] using Nat.choose_pos hkn)
  have scale (c : ℝ) (f : Finset (Fin n) → ℝ) : avg s (fun i => c*f i) = c*avg s f := by simp only [avg,←mul_sum]; ring
  change avg s (fun S => ((1+2*p+1/((k:ℝ)-1))*propIn k S A - ((k:ℝ)/(k-1))*(propIn k S A)^2) + (-p^2)) = _
  rw [avg_add_const hs,avg_sub,scale,scale,m1,m2,corrected]
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  field_simp [show (k:ℝ)-1 ≠ 0 by linarith,show (n:ℝ)-1 ≠ 0 by linarith,show (k:ℝ) ≠ 0 by linarith,show (n:ℝ) ≠ 0 by linarith]; ring

theorem corrected_center {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (k p : ℝ) (hk : 1 < k) :
    avg s (fun i => corrected k (f i) p) ≤ avg s (fun i => corrected k (f i) (avg s f)) := by
  simp_rw [corrected_eq k _ _ hk, ← sub_neg_eq_add, avg_sub]
  linarith [center_improves hs f p]

end CubeRestrict

open SimpleGraph
open scoped BigOperators

namespace CubeRestrict

variable {n : ℕ}

/-- The bits on the fixed coordinates of a face. -/
abbrev FaceLabel (S : Finset (Fin n)) := {i : Fin n // i ∉ S} → Bool

/-- Splitting a cube vertex into its fixed bits and its free bits. -/
def faceVertexEquiv (S : Finset (Fin n)) : (Fin n → Bool) ≃ FaceLabel S × (↥S → Bool) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)).trans (Equiv.prodComm _ _)

@[simp] theorem faceVertexEquiv_apply (S : Finset (Fin n)) (v : Fin n → Bool) :
    faceVertexEquiv S v = (fun i : {i : Fin n // i ∉ S} => v i, fun i : ↥S => v i) := rfl

/-- The ambient vertex with the given fixed and free bits. -/
def faceVertex (S : Finset (Fin n)) (a : FaceLabel S) (x : ↥S → Bool) : Fin n → Bool :=
  (faceVertexEquiv S).symm (a, x)

@[simp] theorem faceVertex_mem {S : Finset (Fin n)} (a : FaceLabel S) (x : ↥S → Bool)
    (i : ↥S) : faceVertex S a x i = x i := by
  exact congrFun (congrArg Prod.snd ((faceVertexEquiv S).apply_symm_apply (a, x))) i

@[simp] theorem faceVertex_notMem {S : Finset (Fin n)} (a : FaceLabel S) (x : ↥S → Bool)
    (i : {i : Fin n // i ∉ S}) : faceVertex S a x i = a i := by
  exact congrFun (congrArg Prod.fst ((faceVertexEquiv S).apply_symm_apply (a, x))) i

@[simp] theorem faceVertex_reconstruct (S : Finset (Fin n)) (v : Fin n → Bool) :
    faceVertex S (fun i => v i) (fun i => v i) = v :=
  (faceVertexEquiv S).symm_apply_apply v

/-- A sum over ambient vertices is the iterated sum over faces and their vertices. -/
theorem sum_faceVertices {M : Type*} [AddCommMonoid M] (S : Finset (Fin n))
    (f : (Fin n → Bool) → M) :
    (∑ v, f v) = ∑ a : FaceLabel S, ∑ x : ↥S → Bool, f (faceVertex S a x) := by
  rw [← Fintype.sum_prod_type (fun p : FaceLabel S × (↥S → Bool) => f (faceVertex S p.1 p.2))]
  exact (Equiv.sum_comp (faceVertexEquiv S).symm f).symm

/-- The induced graph on the face with free coordinates `S` and fixed bits `a`. -/
def faceGraph (H : SimpleGraph (Fin n → Bool)) (S : Finset (Fin n)) (a : FaceLabel S) :
    SimpleGraph (↥S → Bool) :=
  H.comap (faceVertex S a)

@[simp] theorem faceGraph_adj {H : SimpleGraph (Fin n → Bool)} {S : Finset (Fin n)}
    {a : FaceLabel S} {x y : ↥S → Bool} :
    (faceGraph H S a).Adj x y ↔ H.Adj (faceVertex S a x) (faceVertex S a y) := Iff.rfl

instance (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) (a : FaceLabel S) : DecidableRel (faceGraph H S a).Adj :=
  inferInstanceAs (DecidableRel (H.comap (faceVertex S a)).Adj)

/-- Reconstructing the ambient bits gives an induced graph embedding. -/
def faceGraphEmbedding (H : SimpleGraph (Fin n → Bool)) (S : Finset (Fin n)) (a : FaceLabel S) :
    faceGraph H S a ↪g H :=
  SimpleGraph.Embedding.comap
    ⟨faceVertex S a, fun _ _ h => congrArg Prod.snd ((faceVertexEquiv S).symm.injective h)⟩ H

@[simp] theorem faceGraphEmbedding_apply (H : SimpleGraph (Fin n → Bool))
    (S : Finset (Fin n)) (a : FaceLabel S) (x : ↥S → Bool) :
    faceGraphEmbedding H S a x = faceVertex S a x := rfl

theorem faceGraph_c4Free {H : SimpleGraph (Fin n → Bool)} (hfree : ¬ cycleGraph 4 ⊑ H)
    (S : Finset (Fin n)) (a : FaceLabel S) : ¬ cycleGraph 4 ⊑ faceGraph H S a :=
  fun h => hfree (h.trans ⟨(faceGraphEmbedding H S a).toCopy⟩)

/-- Flip the bit in one coordinate. -/
def flip {ι : Type*} [DecidableEq ι] (v : ι → Bool) (i : ι) : ι → Bool :=
  Function.update v i (!v i)

@[simp] theorem flip_apply_self {ι : Type*} [DecidableEq ι] (v : ι → Bool) (i : ι) :
    flip v i i = !v i := by simp [flip]

theorem flip_apply_ne {ι : Type*} [DecidableEq ι] (v : ι → Bool) {i j : ι} (h : j ≠ i) :
    flip v i j = v j := by simp [flip, h]

theorem flip_injective {ι : Type*} [DecidableEq ι] (v : ι → Bool) :
    Function.Injective (flip v) := by
  intro i j h
  by_contra hij
  have heq := congrFun h i
  simp [flip_apply_ne v hij] at heq

theorem hypercube_adj_iff_exists_flip {v w : Fin n → Bool} :
    (hypercube n).Adj v w ↔ ∃ i : Fin n, w = flip v i := by
  rw [hypercube_adj]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    have hdiff (j : Fin n) : v j ≠ w j ↔ j = i := by
      simpa using Finset.ext_iff.mp hi j
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      have hne := (hdiff i).mpr rfl
      cases hv : v i <;> cases hw : w i <;> simp_all
    · rw [flip_apply_ne v hj]
      exact (not_ne_iff.mp (fun hne => hj ((hdiff j).mp hne))).symm
  · rintro ⟨i, rfl⟩
    apply Finset.card_eq_one.mpr
    refine ⟨i, Finset.ext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, flip_apply_ne v hj]

@[simp] theorem faceVertex_flip {S : Finset (Fin n)} (a : FaceLabel S) (x : ↥S → Bool)
    (i : ↥S) : faceVertex S a (flip x i) = flip (faceVertex S a x) i := by
  funext j
  by_cases hj : j ∈ S
  · let k : ↥S := ⟨j, hj⟩
    change faceVertex S a (flip x i) k = flip (faceVertex S a x) i k
    by_cases hki : k = i
    · simp [hki]
    · have hval : (k : Fin n) ≠ i := fun h => hki (Subtype.ext h)
      simp [flip_apply_ne _ hki, flip_apply_ne _ hval]
  · let k : {i : Fin n // i ∉ S} := ⟨j, hj⟩
    have hval : (k : Fin n) ≠ i := by
      intro h
      change j = (i : Fin n) at h
      exact hj (h ▸ i.property)
    change faceVertex S a (flip x i) k = flip (faceVertex S a x) i k
    simp [flip_apply_ne _ hval]

/-- A face vertex has one neighbor per retained direction whose flip is an ambient edge. -/
theorem faceGraph_degree (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (hH : H ≤ hypercube n) (S : Finset (Fin n)) (a : FaceLabel S) (x : ↥S → Bool) :
    (faceGraph H S a).degree x =
      (S.filter fun i => H.Adj (faceVertex S a x) (flip (faceVertex S a x) i)).card := by
  rw [← card_neighborFinset_eq_degree, eq_comm]
  refine Finset.card_bij (fun i hi => flip x ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    rw [mem_neighborFinset, faceGraph_adj, faceVertex_flip]
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj h
    exact congrArg Subtype.val (flip_injective x h)
  · intro y hy
    have hadj := faceGraph_adj.mp ((mem_neighborFinset _ _ _).mp hy)
    obtain ⟨i, hi⟩ := hypercube_adj_iff_exists_flip.mp (hH hadj)
    have hiS : i ∈ S := by
      by_contra h
      let j : {i : Fin n // i ∉ S} := ⟨i, h⟩
      have heq : faceVertex S a y j = flip (faceVertex S a x) j j := congrFun hi i
      simp at heq
    refine ⟨i, Finset.mem_filter.mpr ⟨hiS, hi ▸ hadj⟩, ?_⟩
    funext j
    have heq := congrFun hi j.val
    rw [← faceVertex_flip a x ⟨i, hiS⟩] at heq
    simpa using heq.symm

end CubeRestrict

open SimpleGraph

namespace CubeRestrict

variable {n k : ℕ} {S : Finset (Fin n)}

/-- Relabel the free coordinates of a face by `Fin k`. -/
noncomputable def standardFaceVertexEquiv (hS : S.card = k) : (Fin k → Bool) ≃ (↥S → Bool) :=
  (Finset.equivFinOfCardEq hS).symm.arrowCongr (Equiv.refl Bool)

/-- The face graph expressed on the vertices of the standard `k`-cube. -/
noncomputable def standardFaceGraph (H : SimpleGraph (Fin n → Bool)) (hS : S.card = k)
    (a : FaceLabel S) : SimpleGraph (Fin k → Bool) :=
  (faceGraph H S a).comap (standardFaceVertexEquiv hS)

/-- The graph isomorphism from the standard coordinates to the original face. -/
noncomputable def standardFaceIso (H : SimpleGraph (Fin n → Bool)) (hS : S.card = k)
    (a : FaceLabel S) : standardFaceGraph H hS a ≃g faceGraph H S a :=
  SimpleGraph.Iso.comap (standardFaceVertexEquiv hS) (faceGraph H S a)

/-- Edges in the reindexed face differ in a single standard coordinate. -/
theorem standardFaceGraph_le {H : SimpleGraph (Fin n → Bool)} (hH : H ≤ hypercube n)
    (hS : S.card = k) (a : FaceLabel S) : standardFaceGraph H hS a ≤ hypercube k := by
  let e : ↥S ≃ Fin k := Finset.equivFinOfCardEq hS
  let b := standardFaceVertexEquiv hS
  intro x y hxy
  change H.Adj (faceVertex S a (b x)) (faceVertex S a (b y)) at hxy
  obtain ⟨i, hi⟩ := hypercube_adj_iff_exists_flip.mp (hH hxy)
  have hiS : i ∈ S := by
    by_contra h
    let j : {i : Fin n // i ∉ S} := ⟨i, h⟩
    have heq : faceVertex S a (b y) j = flip (faceVertex S a (b x)) j j := congrFun hi i
    simp at heq
  let j : ↥S := ⟨i, hiS⟩
  have hflip : b (flip x (e j)) = flip (b x) j := by
    change flip x (e j) ∘ e = flip (x ∘ e) j
    simpa [flip] using Function.update_comp_equiv x e (e j) (!(x (e j)))
  apply hypercube_adj_iff_exists_flip.mpr
  refine ⟨e j, b.injective ?_⟩
  apply (faceGraphEmbedding H S a).injective
  simpa only [faceGraphEmbedding_apply, hflip, faceVertex_flip] using hi

/-- A face with `k` free coordinates is isomorphic to a subgraph of the standard `k`-cube. -/
theorem standard_face {H : SimpleGraph (Fin n → Bool)} (hH : H ≤ hypercube n)
    (S : Finset (Fin n)) (hS : S.card = k) (a : FaceLabel S) :
    ∃ G : SimpleGraph (Fin k → Bool), G ≤ hypercube k ∧ Nonempty (G ≃g faceGraph H S a) :=
  ⟨standardFaceGraph H hS a, standardFaceGraph_le hH hS a, ⟨standardFaceIso H hS a⟩⟩

noncomputable instance (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj] (hS : S.card = k)
    (a : FaceLabel S) : DecidableRel (standardFaceGraph H hS a).Adj :=
  inferInstanceAs (DecidableRel ((faceGraph H S a).comap (standardFaceVertexEquiv hS)).Adj)

/-- The standard-coordinate graph preserves degrees at corresponding vertices. -/
theorem standardFace_degree (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (hS : S.card = k) (a : FaceLabel S) (x : Fin k → Bool) :
    (standardFaceGraph H hS a).degree x =
      (faceGraph H S a).degree (standardFaceVertexEquiv hS x) :=
  ((standardFaceIso H hS a).degree_eq x).symm

end CubeRestrict

/-! Every cubical graph has a face of any prescribed dimension ≥2 with no smaller corrected score. -/
namespace CubeRestrict
open Finset SimpleGraph

noncomputable def quality {ι : Type*} [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  let f (v : ι) := (G.degree v:ℝ)/k
  avg univ (fun v => corrected k (f v) (avg univ f))

theorem face_avg {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    avg univ f = avg univ (fun a => avg univ (fun x => f (faceVertex S a x))) := by
  have hc := Fintype.card_congr (faceVertexEquiv S)
  simp only [Fintype.card_prod] at hc
  simp only [avg,card_univ, ← sum_div]; rw [sum_faceVertices S f, hc, Nat.cast_mul]; ring

theorem ambient_degree {n : ℕ} (H : SimpleGraph (Fin n → Bool)) [DecidableRel H.Adj]
    (hH : H ≤ hypercube n) (v : Fin n → Bool) :
    H.degree v = (univ.filter (fun i => H.Adj v (flip v i))).card := by
  rw [← card_neighborFinset_eq_degree, eq_comm]
  apply Finset.card_bij (fun i _ => flip v i)
  · intro i hi; exact (mem_neighborFinset _ _ _).2 (mem_filter.mp hi).2
  · intro i _ j _ h; exact flip_injective v h
  · intro y hy; have h := (mem_neighborFinset _ _ _).1 hy
    obtain ⟨i,hi⟩ := hypercube_adj_iff_exists_flip.mp (hH h)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, hi ▸ h⟩,hi.symm⟩

theorem face_quality {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hH : H ≤ hypercube n) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∃ a : FaceLabel S,
      quality H n ≤ quality (faceGraph H S a) k := by
  classical
  let A (v : Fin n → Bool) := univ.filter (fun i => H.Adj v (flip v i))
  let p := avg univ (fun v => (H.degree v : ℝ)/n)
  let g (S : Finset (Fin n)) (v : Fin n → Bool) := corrected k (propIn k S (A v)) p
  have hs : (directions n k).Nonempty := Finset.card_pos.mp (by simpa [directions] using Nat.choose_pos hkn)
  have he : avg (directions n k) (fun S => avg univ (g S)) = quality H n := by
    rw [avg_comm]; unfold quality; congr 1; funext v
    rw [show avg (directions n k) (fun S => g S v) = _ from exact_score hk hkn (A v) p]
    rw [show (A v).card = H.degree v from (ambient_degree H hH v).symm]
  obtain ⟨S,hS,h⟩ := exists_ge_avg hs (fun S => avg univ (g S))
  rw [he,face_avg S] at h
  obtain ⟨a,_,ha⟩ := exists_ge_avg (univ_nonempty : (univ : Finset (FaceLabel S)).Nonempty)
    (fun a => avg univ (fun x => g S (faceVertex S a x)))
  refine ⟨S,(mem_powersetCard.mp hS).2,a,(h.trans ha).trans ?_⟩
  let f (x : ↥S → Bool) := ((faceGraph H S a).degree x:ℝ)/k
  have hx (x : ↥S → Bool) : propIn k S (A (faceVertex S a x)) = f x := by
    have he : S ∩ A (faceVertex S a x) = S.filter (fun i => H.Adj (faceVertex S a x) (flip (faceVertex S a x) i)) := by
      ext i; simp [A]
    simp only [propIn,f,faceGraph_degree H hH,he]
  change avg univ (fun x => corrected k (propIn k S (A (faceVertex S a x))) p) ≤ _
  simp_rw [hx]
  exact corrected_center univ_nonempty f k p (by exact_mod_cast (show 1 < k by omega))

end CubeRestrict

/-! The corrected score bound in the original hypercube density and variance notation. -/

namespace CubeRestrict

open Finset SimpleGraph
open scoped Classical BigOperators

/-- The original density and variance bounds give a strict lower bound for the corrected score. -/
theorem initial_corrected_score {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (hd : (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (H.edgeSet.ncard : ℝ))
    (hV : let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
          (∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2) <
            (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) :
    let p := avg univ (fun v => (H.degree v : ℝ) / n)
    1 / 2 + ε / 2 < avg univ (fun v => corrected n ((H.degree v : ℝ) / n) p) := by
  let r (v : Fin n → Bool) : ℝ := (H.degree v : ℝ) / n
  let p := avg univ r
  let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
  change 1 / 2 + ε / 2 < avg univ (fun v => corrected n (r v) p)
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hcard : ((univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp
  have hdegree : (∑ v : Fin n → Bool, (H.degree v : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard H
  have hmean : p = dbar / n := by
    dsimp only [p, dbar, r, avg]
    rw [← Finset.sum_div, hdegree, hcard]
    ring
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    nth_rewrite 1 [show n = n - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have hp : 1 / 2 + ε ≤ p := by
    rw [hmean]
    dsimp only [dbar]
    rw [hpow]
    apply (le_div_iff₀ hn₀).2
    apply (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ (n - 1))).2
    convert mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring
  have hnorm : avg univ (fun v => (r v - p)^2) =
      (∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar)^2) / ((n : ℝ)^2 * (2 : ℝ)^n) := by
    rw [hmean]
    simp only [avg, r, ← sub_div, div_pow, ← Finset.sum_div, hcard, div_div]
  have hvar : avg univ (fun v => (r v - p)^2) < ε / 2 := by
    rw [hnorm]
    apply (div_lt_iff₀ (by positivity)).2
    simpa only [mul_assoc] using hV
  have hlow : avg univ (fun v => r v - (r v - p)^2) ≤
      avg univ (fun v => corrected n (r v) p) := by
    apply avg_mono
    intro v _
    rw [corrected_eq _ _ _ hn₁]
    have hr₀ : 0 ≤ r v := by dsimp only [r]; positivity
    have hr₁ : r v ≤ 1 := by
      apply (div_le_iff₀ hn₀).2
      rw [one_mul]
      exact_mod_cast (show H.degree v ≤ n by
        rw [OMA.R_Erdos86_erdos_86_R2.degree_eq_card_flip H hH v]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hr₀ (sub_nonneg.mpr hr₁)) (sub_nonneg.mpr hn₁.le))
  rw [avg_sub] at hlow
  change p - _ ≤ _ at hlow
  linarith

end CubeRestrict

open Finset SimpleGraph CubeRestrict

private theorem quality_iso {ι κ : Type*} [Fintype ι] [Fintype κ] (G : SimpleGraph ι)
    (H : SimpleGraph κ) [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    quality G k = quality H k := by
  have trans_avg (f : κ → ℝ) : avg univ (fun x => f (e x)) = avg univ f := by
    simp only [avg,card_univ]; rw [Fintype.card_congr e.toEquiv]; congr 1
    exact Equiv.sum_comp e.toEquiv f
  unfold quality
  simp_rw [← e.degree_eq]
  rw [trans_avg (fun v => (H.degree v:ℝ)/k)]
  apply trans_avg (fun v => corrected k ((H.degree v:ℝ)/k) _)

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1.H1 := by
  classical
  intro k n ε hk hkn H hH hfree hd hV
  have hstart := initial_corrected_score (ε:=ε) (by omega : 2 ≤ n) H hH hd hV
  obtain ⟨S,hS,a,hface⟩ := face_quality hk hkn H hH
  obtain ⟨G,hG,⟨e⟩⟩ := standard_face hH S hS a
  refine ⟨G,hG,fun h => faceGraph_c4Free hfree S a (h.trans ⟨e.toCopy⟩),?_⟩
  have hq : 1/2+ε/2 < quality G k := by rw [quality_iso _ _ e]; exact hstart.trans_le hface
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  simpa [quality,avg,Fintype.card_fun,corrected_eq k _ _ hk'] using hq
