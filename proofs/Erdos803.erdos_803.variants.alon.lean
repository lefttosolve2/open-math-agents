import FormalConjectures.ErdosProblems.«803»
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Alon's dyadic random bipartite construction for the balanced-subgraph bound. -/

namespace Alon803

open Filter Finset Real SimpleGraph
open scoped BigOperators Classical
noncomputable section

def mass {Ω : Type*} [Fintype Ω] (E : Finset Ω) : ℝ := (E.card : ℝ) / Fintype.card Ω

lemma mass_mono {Ω : Type*} [Fintype Ω] {E F : Finset Ω} (h : E ⊆ F) : mass E ≤ mass F :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

lemma mass_union_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] (s : Finset ι) (E : ι → Finset Ω) :
    mass (s.biUnion E) ≤ ∑ i ∈ s, mass (E i) := by
  unfold mass; rw [← sum_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)

lemma exists_not_mem_of_mass_sum_lt_one {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (s : Finset ι) (E : ι → Finset Ω) (h : ∑ i ∈ s, mass (E i) < 1) :
    ∃ x : Ω, ∀ i ∈ s, x ∉ E i := by
  by_contra! hf
  have he : s.biUnion E = (univ : Finset Ω) := eq_univ_of_forall fun x => mem_biUnion.mpr (hf x)
  have h1 : mass (univ : Finset Ω) = 1 := by simp [mass, Nat.ne_of_gt (Fintype.card_pos (α := Ω))]
  have hb := mass_union_le s E
  rw [he, h1] at hb; linarith

lemma fixed_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (s : Finset ι) (f : (i : ι) → β i)
    {p : ℝ} (hs : ∀ i ∈ s, (1 : ℝ) / Fintype.card (β i) ≤ p) :
    mass (univ.filter fun g : (i : ι) → β i => ∀ i ∈ s, g i = f i) ≤ p ^ s.card := by
  let t : (i : ι) → Finset (β i) := fun i => if i ∈ s then {f i} else univ
  have he : (univ.filter fun g : (i : ι) → β i => ∀ i ∈ s, g i = f i) = Fintype.piFinset t := by
    ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun hg i => by by_cases hi : i ∈ s <;> simp [t, hi]; exact hg i hi,
      fun hg i hi => by simpa [t, hi] using hg i⟩
  rw [he, mass, Fintype.card_piFinset, Fintype.card_pi]; push_cast
  rw [← prod_div_distrib, ← prod_subset (subset_univ s) (f := fun i => (t i).card / (Fintype.card (β i) : ℝ))
    fun i _ hi => by simp [t, hi, Nat.ne_of_gt (Fintype.card_pos (α := β i))]]
  exact (prod_le_prod (fun _ _ => by positivity) fun i hi => by simpa [t, hi] using hs i hi).trans_eq (by simp)

abbrev Choice {A I : Type*} (B : I → Type*) := (j : A × I) → B j.2

def realizes {A I : Type*} (B : I → Type*) (g : Choice (A := A) B) (e : A × Sigma B) : Prop :=
  g (e.1, e.2.1) = e.2.2

def edges {A I : Type*} (B : I → Type*) (g : Choice (A := A) B) (P : Finset A) (Q : Finset (Sigma B)) :
    Finset (A × Sigma B) := (P ×ˢ Q).filter (realizes B g)

lemma chosen_edges_mass {A I : Type*} [Fintype A] [Fintype I] (B : I → Type*)
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (F : Finset (A × Sigma B)) {p : ℝ}
    (hp : 0 ≤ p) (hF : ∀ e ∈ F, (1 : ℝ) / Fintype.card (B e.2.1) ≤ p) :
    mass (univ.filter fun g : Choice B => ∀ e ∈ F, realizes B g e) ≤ p ^ F.card := by
  let E := univ.filter fun g : Choice (A := A) B => ∀ e ∈ F, realizes B g e
  change mass E ≤ _
  by_cases he : E.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp he, mass, pow_nonneg hp]
  obtain ⟨f, hf⟩ := he; have hf' : ∀ e ∈ F, realizes B f e := (mem_filter.mp hf).2
  let key : A × Sigma B → A × I := fun e => (e.1, e.2.1)
  have hkey : Set.InjOn key (F : Set (A × Sigma B)) := by
    rintro ⟨a, i, x⟩ hu ⟨b, j, y⟩ hv hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, i) = (b, j) from hij)
    simpa only [Prod.mk.injEq, Sigma.mk.injEq, true_and, heq_eq_eq] using
      (hf' (a, ⟨i, x⟩) hu).symm.trans (hf' (a, ⟨i, y⟩) hv)
  have hi : ∀ j ∈ F.image key, (1 : ℝ) / Fintype.card (B j.2) ≤ p := fun j hj => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hj; exact hF e he
  have hsub : E ⊆ univ.filter fun g : Choice B => ∀ j ∈ F.image key, g j = f j := fun g hg =>
    mem_filter.mpr ⟨mem_univ _, fun j hj => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hj; exact ((mem_filter.mp hg).2 e he).trans (hf' e he).symm⟩
  exact (mass_mono hsub).trans (by simpa only [card_image_of_injOn hkey] using fixed_mass (F.image key) f hi)

lemma rectangle_mass {A I : Type*} [Fintype A] [Fintype I] (B : I → Type*)
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (P : Finset A) (Q : Finset (Sigma B))
    (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hQ : ∀ b ∈ Q, (1 : ℝ) / Fintype.card (B b.1) ≤ p) :
    mass (univ.filter fun g : Choice B => k ≤ (edges B g P Q).card) ≤
      ((P.card * Q.card).choose k : ℝ) * p ^ k := by
  let C := (P ×ˢ Q).powersetCard k
  let E (F : Finset (A × Sigma B)) := univ.filter fun g : Choice B => ∀ e ∈ F, realizes B g e
  have hs : (univ.filter fun g : Choice B => k ≤ (edges B g P Q).card) ⊆ C.biUnion E := fun g hg => by
    obtain ⟨F, hF, he⟩ := exists_subset_card_eq (mem_filter.mp hg).2
    exact mem_biUnion.mpr ⟨F, mem_powersetCard.mpr ⟨hF.trans (filter_subset _ _), he⟩,
      mem_filter.mpr ⟨mem_univ _, fun e he => (mem_filter.mp (hF he)).2⟩⟩
  calc _ ≤ mass (C.biUnion E) := mass_mono hs
       _ ≤ ∑ F ∈ C, mass (E F) := mass_union_le C E
       _ ≤ ∑ _F ∈ C, p ^ k := sum_le_sum fun F hF => by
           obtain ⟨hFPQ, hk⟩ := mem_powersetCard.mp hF; rw [← hk]
           exact chosen_edges_mass B F hp fun e he => hQ _ (mem_product.mp (hFPQ he)).2
       _ = _ := by simp [C, card_powersetCard, card_product]

def cutoff (K : ℕ) : ℕ := 2 ^ (K / 8)
def threshold (K : ℕ) : ℕ := 32 + 8 * Nat.sqrt K

private lemma two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

lemma small_count {K m a b : ℕ} (hK : 32 ≤ K) (hm : m ≤ cutoff K) (ha : a ≤ m) (hb : b ≤ m) :
    ((a * b).choose (32 * m) : ℝ) * (1 / (2 : ℝ) ^ (K / 2)) ^ (32 * m) ≤ 1 / (2 : ℝ) ^ (6 * (K + 1) * m) := by
  let k := 32 * m
  have hab : a * b ≤ 2 ^ (2 * (K / 8)) :=
    (Nat.mul_le_mul ha hb).trans ((Nat.mul_le_mul hm hm).trans (by simp [cutoff, two_mul, pow_add]))
  have hE : 2 * (K / 8) * k + 6 * (K + 1) * m ≤ (K / 2) * k := by
    simpa [k, Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right m (by omega : 2 * (K / 8) * 32 + 6 * (K + 1) ≤ (K / 2) * 32)
  have hcap : ((a * b).choose k : ℝ) ≤ ((2 : ℝ) ^ (2 * (K / 8))) ^ k := by
    exact_mod_cast (Nat.choose_le_pow (a * b) k).trans (Nat.pow_le_pow_left hab k)
  change _ * (1 / (2 : ℝ) ^ (K / 2)) ^ k ≤ _
  calc _ ≤ ((2 : ℝ) ^ (2 * (K / 8))) ^ k * (1 / (2 : ℝ) ^ (K / 2)) ^ k := by gcongr
       _ = (2 : ℝ) ^ (2 * (K / 8) * k) / (2 : ℝ) ^ (K / 2 * k) := by simp only [div_pow, one_pow, ← pow_mul, mul_one_div]
       _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by rw [← pow_add, one_mul]; exact two_pow_le hE)

lemma threshold_le_log (K m t : ℕ) (hK : 32 ≤ K) (hKt : 32 * (t + 1) ^ 2 ≤ K) (hm : 2 ^ (K / 8) < m) :
    (32 + 8 * (Nat.sqrt K : ℝ) ≤ 80 * √(log (m : ℝ))) ∧ ((t : ℝ) + 1 ≤ √(log (m : ℝ))) := by
  have h2 : (1 / 2 : ℝ) ≤ log 2 := (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans log_two_gt_d9.le
  have hlog := log_le_log (by positivity) (by exact_mod_cast hm.le : (2 : ℝ) ^ (K / 8) ≤ m)
  rw [log_pow] at hlog
  have hceil : (K : ℝ) ≤ 16 * ((K / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ 16 * (K / 8))
  have hKlog : (K : ℝ) ≤ 32 * log (m : ℝ) := by
    linarith only [hceil, hlog, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((K / 8 : ℕ) : ℝ))]
  have hKreal : (32 : ℝ) ≤ K := by exact_mod_cast hK
  have hlogpos : 1 ≤ log (m : ℝ) := by linarith
  have hnatroot : (Nat.sqrt K : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast Nat.sqrt_le' K
  have hh : (Nat.sqrt K : ℝ) ≤ 6 * √(log (m : ℝ)) := by
    have hpowroot : (6 * √(log (m : ℝ))) ^ 2 = 36 * log (m : ℝ) := by rw [mul_pow, sq_sqrt (by linarith)]; norm_num
    exact le_of_sq_le_sq (by linarith only [hnatroot, hpowroot, hKlog, hlogpos]) (by positivity)
  refine ⟨by linarith only [hh, one_le_sqrt.mpr hlogpos], le_sqrt_of_sq_le ?_⟩
  linarith only [(by exact_mod_cast hKt : (32 : ℝ) * ((t : ℝ) + 1) ^ 2 ≤ K), hKlog]

lemma large_count {K m a b : ℕ} (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m) :
    ((a * b).choose (threshold K * m) : ℝ) * (1 / ((m : ℝ) * (2 : ℝ) ^ threshold K)) ^ (threshold K * m)
      ≤ 1 / (2 : ℝ) ^ (6 * (K + 1) * m) := by
  let r := threshold K; let k := r * m; have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : ((a * b).choose k : ℝ) ≤ ((m : ℝ) * m) ^ k / k.factorial :=
    (Nat.choose_le_pow_div (α := ℝ) k (a * b)).trans (by gcongr; exact_mod_cast Nat.mul_le_mul ha hb)
  have he : exp (m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    rw [pow_mul, show (m : ℝ) = (m : ℝ) * 1 by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg _) (exp_one_lt_three.le.trans (by norm_num)) _
  have htsq : 6 * (K + 1) + 2 ≤ r ^ 2 := by
    have hroot : K < (Nat.sqrt K + 1) ^ 2 := Nat.lt_succ_sqrt' K
    have h₂ := Nat.pow_le_pow_left (by dsimp [r]; unfold threshold; omega : 8 * (Nat.sqrt K + 1) ≤ r) 2
    rw [mul_pow] at h₂; norm_num at h₂; omega
  have hh : 2 * m + 6 * (K + 1) * m ≤ r * k := by
    simpa [r, k, Nat.add_mul, Nat.mul_assoc, pow_two, Nat.add_comm] using Nat.mul_le_mul_right m htsq
  change _ * (1 / ((m : ℝ) * (2 : ℝ) ^ r)) ^ k ≤ _
  calc _ ≤ ((m : ℝ) * m) ^ k / k.factorial * (1 / ((m : ℝ) * (2 : ℝ) ^ r)) ^ k := by gcongr
       _ = ((m : ℝ) ^ k / k.factorial) / (2 : ℝ) ^ (r * k) := by
           rw [div_pow, one_pow, mul_pow, mul_pow, ← pow_mul]
           have hm' : (m : ℝ) ^ k ≠ 0 := (pow_pos hmR _).ne'; field_simp
       _ ≤ exp (m : ℝ) / (2 : ℝ) ^ (r * k) := div_le_div_of_nonneg_right (pow_div_factorial_le_exp m hmR.le k) (by positivity)
       _ ≤ (2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (r * k) := div_le_div_of_nonneg_right he (by positivity)
       _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by rw [← pow_add, one_mul]; exact two_pow_le hh)

private def boundedSets (X : Type*) [Fintype X] (m : ℕ) : Finset (Finset X) :=
  (Finset.range (m + 1)).biUnion fun k => (univ : Finset X).powersetCard k

private lemma mem_boundedSets {X : Type*} [Fintype X] {P : Finset X} {m : ℕ} :
    P ∈ boundedSets X m ↔ P.card ≤ m := by
  simp [boundedSets, mem_biUnion, mem_powersetCard]

private lemma card_boundedSets {X : Type*} [Fintype X] {N : ℕ} (hN : 2 ≤ N) (hX : Fintype.card X ≤ N) (m : ℕ) :
    (boundedSets X m).card ≤ N ^ (2 * m) := by
  have hpow : m + 1 ≤ 2 ^ m := by induction m with | zero => simp | succ m ih => rw [pow_succ]; omega
  unfold boundedSets
  calc _ ≤ ∑ k ∈ Finset.range (m + 1), ((univ : Finset X).powersetCard k).card := card_biUnion_le
       _ ≤ ∑ _k ∈ Finset.range (m + 1), N ^ m := sum_le_sum fun k hk => by
           rw [card_powersetCard, card_univ]
           exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hX _).trans
             (Nat.pow_le_pow_right (by omega) (by simpa using hk)))
       _ = (m + 1) * N ^ m := by simp
       _ ≤ N ^ (2 * m) := by rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (hpow.trans (Nat.pow_le_pow_left hN _))

def largePart {I : Type*} (B : I → Type*) [∀ i, Fintype (B i)] (K m : ℕ) (Q : Finset (Sigma B)) :=
  Q.filter fun b => m * 2 ^ threshold K ≤ Fintype.card (B b.1)

private def trim {I : Type*} (B : I → Type*) [∀ i, Fintype (B i)] (K m : ℕ) (Q : Finset (Sigma B)) :=
  if m ≤ cutoff K then Q else largePart B K m Q

private def edgeLimit (K m : ℕ) : ℕ := if m ≤ cutoff K then 32 * m else threshold K * m

lemma exists_good {A I : Type*} [Fintype A] [Fintype I] (B : I → Type*) [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {K : ℕ} (n : ℕ) (hK : 32 ≤ K) (hA : Fintype.card A ≤ 2 ^ (K + 1)) (hB : Fintype.card (Sigma B) ≤ 2 ^ (K + 1))
    (hmin : ∀ i, 2 ^ (K / 2) ≤ Fintype.card (B i)) :
    ∃ g : Choice (A := A) B, ∀ m ∈ Finset.Icc 1 n, ∀ (P : Finset A) (Q : Finset (Sigma B)),
      P.card ≤ m → Q.card ≤ m →
      (m ≤ cutoff K → (edges B g P Q).card ≤ 32 * m) ∧
      (cutoff K < m → (edges B g P (largePart B K m Q)).card ≤ threshold K * m) := by
  let bad (m : ℕ) : Finset (Choice (A := A) B) :=
    (boundedSets A m ×ˢ boundedSets (Sigma B) m).biUnion fun pq =>
      univ.filter fun g => edgeLimit K m ≤ (edges B g pq.1 (trim B K m pq.2)).card
  have hsum : ∑ m ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ m < 1 := calc
    _ ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ m * (1 / 4) := by
        rw [show Finset.Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        simpa only [pow_add, pow_one, mul_comm] using
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right (1 / 4)).sum_le_tsum
            (Finset.range n) fun _ _ => by positivity
    _ < _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hbad {m : ℕ} (hm : 0 < m) : mass (bad m) ≤ (1 / 4 : ℝ) ^ m := by
    let Z := boundedSets A m ×ˢ boundedSets (Sigma B) m
    let E (pq : Finset A × Finset (Sigma B)) : Finset (Choice (A := A) B) :=
      univ.filter fun g => edgeLimit K m ≤ (edges B g pq.1 (trim B K m pq.2)).card
    have h₂ : 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; have := Nat.one_le_pow K 2 (by decide); omega
    have hZR : (Z.card : ℝ) ≤ (2 : ℝ) ^ (4 * (K + 1) * m) := by
      exact_mod_cast (by rw [card_product]; calc
        _ ≤ ((2 : ℕ) ^ (K + 1)) ^ (2 * m) * ((2 : ℕ) ^ (K + 1)) ^ (2 * m) :=
            Nat.mul_le_mul (card_boundedSets h₂ hA m) (card_boundedSets h₂ hB m)
        _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring : Z.card ≤ 2 ^ (4 * (K + 1) * m))
    calc _ ≤ ∑ pq ∈ Z, mass (E pq) := mass_union_le Z E
         _ ≤ ∑ _pq ∈ Z, 1 / (2 : ℝ) ^ (6 * (K + 1) * m) := sum_le_sum fun pq hpq => by
             obtain ⟨hP, hQ⟩ := mem_product.mp hpq
             have hPcard : pq.1.card ≤ m := mem_boundedSets.mp hP
             have hQcard : pq.2.card ≤ m := mem_boundedSets.mp hQ
             change mass (univ.filter fun g : Choice B => edgeLimit K m ≤ (edges B g pq.1 (trim B K m pq.2)).card) ≤ _
             by_cases hs : m ≤ cutoff K
             · rw [trim, if_pos hs, edgeLimit, if_pos hs]
               exact (rectangle_mass B pq.1 pq.2 (32 * m) (p := 1 / (2 : ℝ) ^ (K / 2)) (by positivity) fun b _ =>
                 one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmin b.1)).trans
                 (small_count hK hs hPcard hQcard)
             · rw [trim, if_neg hs, edgeLimit, if_neg hs]
               refine (rectangle_mass B pq.1 (largePart B K m pq.2) (threshold K * m)
                 (p := 1 / ((m : ℝ) * (2 : ℝ) ^ threshold K)) (by positivity) fun b hb =>
                   one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_filter.mp hb).2)).trans
                 (large_count hm hPcard ((card_filter_le _ _).trans hQcard))
         _ = (Z.card : ℝ) * (1 / (2 : ℝ) ^ (6 * (K + 1) * m)) := by simp
         _ ≤ (2 : ℝ) ^ (4 * (K + 1) * m) / (2 : ℝ) ^ (6 * (K + 1) * m) := by
             rw [mul_one_div]; exact div_le_div_of_nonneg_right hZR (by positivity)
         _ ≤ _ := by
             rw [div_pow, one_pow, show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num]
             apply (div_le_div_iff₀ (by positivity) (by positivity)).2; rw [← pow_add, one_mul]
             exact two_pow_le (by have := Nat.add_le_add_left (Nat.mul_le_mul_right m (by omega : 2 ≤ 2 * (K + 1))) (4 * (K + 1) * m); linarith)
  have hmass : ∑ m ∈ Finset.Icc 1 n, mass (bad m) < 1 :=
    (sum_le_sum fun m hm => hbad (by have := (Finset.mem_Icc.mp hm).1; omega)).trans_lt hsum
  obtain ⟨g, hg⟩ := exists_not_mem_of_mass_sum_lt_one (Finset.Icc 1 n) bad hmass
  refine ⟨g, fun m hm P Q hP hQ => ?_⟩
  have hg' : (edges B g P (trim B K m Q)).card < edgeLimit K m := by
    by_contra! hn
    exact hg m hm (mem_biUnion.mpr ⟨(P, Q), mem_product.mpr ⟨mem_boundedSets.mpr hP, mem_boundedSets.mpr hQ⟩,
      mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
  exact ⟨fun h => by simpa only [trim, edgeLimit, if_pos h] using hg'.le,
    fun h => by simpa only [trim, edgeLimit, if_neg h.not_ge] using hg'.le⟩

abbrev DyadicIndex (J : Finset ℕ) := Fin 8 × ↥J
abbrev DyadicBlock (J : Finset ℕ) (i : DyadicIndex J) := Fin (2 ^ i.2.val)
abbrev L (n : ℕ) := Fin (n / 2)
abbrev I (K : ℕ) := DyadicIndex (Ico (K / 2) (K - 4))
abbrev B (K : ℕ) (i : I K) := DyadicBlock (Ico (K / 2) (K - 4)) i

private lemma two_geom (k : ℕ) : (∑ i ∈ Finset.range k, (2 : ℕ) ^ i) + 1 = 2 ^ k := by
  induction k with | zero => simp | succ k ih => rw [sum_range_succ, pow_succ]; omega

lemma card_right (K n : ℕ) (hK : 4 ≤ K) (hN : 2 ^ K ≤ n) : Fintype.card (Sigma (B K)) ≤ n / 2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rw [Fintype.sum_prod_type]; simp [Finset.sum_attach]
  have hs : Ico (K / 2) (K - 4) ⊆ Finset.range (K - 4) := fun _ hi => Finset.mem_range.mpr (mem_Ico.mp hi).2
  have hq := sum_le_sum_of_subset_of_nonneg hs (f := fun i => (2 : ℕ) ^ i) fun _ _ _ => Nat.zero_le _
  have hpow := two_geom (K - 4)
  have he : 2 * (8 * 2 ^ (K - 4)) = 2 ^ K := by
    rw [← mul_assoc, show 2 * 8 = (2 : ℕ) ^ 4 by decide, ← pow_add]; congr 1; omega
  have ht := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 8 (by omega : (∑ i ∈ Ico (K / 2) (K - 4), (2 : ℕ) ^ i) ≤ 2 ^ (K - 4)))
  rw [he] at ht; omega

lemma enough_edges (K n : ℕ) (hK : 32 ≤ K) (hN : 2 ^ K ≤ n) (hn : n ≤ 2 ^ (K + 1)) :
    (n : ℝ) * log n ≤ (Fintype.card (L n) : ℝ) * Fintype.card (I K) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hN
  have hn3 : 3 ≤ n := by have := (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ K)).trans hN; norm_num at this; omega
  have hl : (n : ℝ) ≤ 3 * (Fintype.card (L n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hb : (3 : ℝ) * K ≤ Fintype.card (I K) := by simp [Nat.card_Ico]; exact_mod_cast (by omega : 3 * K ≤ 8 * (K - 4 - K / 2))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog : log n ≤ K := calc
    _ ≤ log ((2 : ℝ) ^ (K + 1)) := log_le_log hnr (by exact_mod_cast hn)
    _ = (K + 1 : ℕ) * log 2 := log_pow _ _
    _ ≤ _ := by
      have h₂ : log 2 ≤ 3 / 4 := log_two_lt_d9.le.trans (by norm_num)
      have hK' : (32 : ℝ) ≤ K := by exact_mod_cast hK
      push_cast; linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K : ℝ) + 1)]
  calc _ ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_left hlog hnr.le
       _ ≤ (3 * (Fintype.card (L n) : ℝ)) * K := mul_le_mul_of_nonneg_right hl (by positivity)
       _ = (Fintype.card (L n) : ℝ) * (3 * K) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

def choiceGraph {A I : Type*} (B : I → Type*) (g : Choice (A := A) B) : SimpleGraph (A ⊕ Sigma B) where
  Adj | .inl a, .inr b => g (a, b.1) = b.2 | .inr b, .inl a => g (a, b.1) = b.2 | _, _ => False
  symm.symm x y h := by cases x <;> cases y <;> exact h
  loopless.irrefl x := by cases x <;> exact not_false

def orientedEdges {A I V : Type*} (B : I → Type*) (g : Choice (A := A) B) [Fintype A] [Fintype (Sigma B)]
    (f : (A ⊕ Sigma B) ↪ V) (H : ((choiceGraph B g).map f).Subgraph) : Finset (A × Sigma B) :=
  univ.filter fun e => H.Adj (f (.inl e.1)) (f (.inr e.2))

lemma coe_edgeFinset_card {V : Type*} {G : SimpleGraph V} [Fintype V] (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe]
  exact ((Sym2.map.injective (f := (Subtype.val : H.verts → V)) Subtype.val_injective).injOn.ncard_image).symm

lemma orientedEdges_card {A I V : Type*} (B : I → Type*) (g : Choice (A := A) B)
    [Fintype A] [Fintype (Sigma B)] [Fintype V] (f : (A ⊕ Sigma B) ↪ V) (H : ((choiceGraph B g).map f).Subgraph) :
    (orientedEdges B g f H).card = H.edgeSet.ncard := by
  let toEdge (e : ↥(orientedEdges B g f H)) : H.edgeSet :=
    ⟨s(f (.inl e.val.1), f (.inr e.val.2)), (mem_filter.mp e.property).2⟩
  have hi : Function.Injective toEdge := fun e e' h => Subtype.ext (by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext (Sum.inl.inj (f.injective ha)) (Sum.inr.inj (f.injective hb))
    · cases f.injective ha)
  have hs : Function.Surjective toEdge := fun ⟨e, he⟩ => by
    induction e using Sym2.ind with | h u v =>
      have huv : H.Adj u v := Subgraph.mem_edgeSet.mp he
      obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj f _ u v).mp huv.adj_sub
      cases x with
      | inl a => cases y with | inl _ => exact hxy.elim | inr b => exact ⟨⟨(a, b), mem_filter.mpr ⟨mem_univ _, huv⟩⟩, rfl⟩
      | inr b => cases y with
        | inl a => exact ⟨⟨(a, b), mem_filter.mpr ⟨mem_univ _, huv.symm⟩⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))⟩
        | inr _ => exact hxy.elim
  simpa only [Fintype.card_coe, Set.fintypeCard_eq_ncard] using Fintype.card_congr (Equiv.ofBijective toEdge ⟨hi, hs⟩)

lemma tiny_card (J : Finset ℕ) (q : ℕ) : (univ.filter fun b : Sigma (DyadicBlock J) => b.1.2.val < q).card ≤ 8 * 2 ^ q := by
  let toBlock (e : ↥(univ.filter fun b : Sigma (DyadicBlock J) => b.1.2.val < q)) :
      Fin 8 × (Σ k : Fin q, Fin (2 ^ k.val)) :=
    (e.val.1.1, ⟨⟨e.val.1.2.val, (mem_filter.mp e.property).2⟩, e.val.2⟩)
  have hi : Function.Injective toBlock := by
    rintro ⟨⟨⟨a, k⟩, x⟩, hx⟩ ⟨⟨⟨a', k'⟩, x'⟩, hx'⟩ h
    have ha : a = a' := congrArg (fun z : Fin 8 × (Σ k : Fin q, Fin (2 ^ k.val)) => z.1) h
    have hk : k = k' := Subtype.ext (congrArg (fun z : Fin 8 × (Σ k : Fin q, Fin (2 ^ k.val)) => z.2.1.val) h)
    subst a' k'
    have hxx : x = x' := by simpa only [toBlock, Prod.mk.injEq, Sigma.mk.injEq, true_and, heq_eq_eq] using h
    subst x'; rfl
  have h := Fintype.card_le_of_injective toBlock hi
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_eq_sum_range] at h
  exact h.trans (Nat.mul_le_mul_left _ (by have := two_geom q; omega))

lemma middle_card (J : Finset ℕ) (q p : ℕ) :
    (univ.filter fun i : DyadicIndex J => q ≤ i.2.val ∧ i.2.val < p).card ≤ 8 * (p - q) := by
  let toIdx (i : ↥(univ.filter fun i : DyadicIndex J => q ≤ i.2.val ∧ i.2.val < p)) : Fin 8 × ↥(Ico q p) :=
    (i.val.1, ⟨i.val.2.val, mem_Ico.mpr (mem_filter.mp i.property).2⟩)
  have hi : Function.Injective toIdx := fun _ _ h => Subtype.ext (Prod.ext
    (congrArg (fun z : Fin 8 × ↥(Ico q p) => z.1) h) (Subtype.ext (congrArg (fun z : Fin 8 × ↥(Ico q p) => z.2.val) h)))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Nat.card_Ico] using Fintype.card_le_of_injective toIdx hi

lemma deg_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℝ} (hD : 0 ≤ D) (hbal : G.IsBalanced D) (v : V) :
    (Fintype.card V : ℝ) * G.degree v ≤ D * (2 * G.edgeFinset.card) := by
  have hsum : Fintype.card V * G.minDegree ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa using sum_le_sum fun x (_ : x ∈ univ) => G.minDegree_le_degree x
  have havg : (Fintype.card V : ℝ) * G.minDegree ≤ 2 * G.edgeFinset.card := by exact_mod_cast hsum
  have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree v
  calc (Fintype.card V : ℝ) * G.degree v ≤ (Fintype.card V : ℝ) * (D * G.minDegree) :=
         mul_le_mul_of_nonneg_left (hdeg.trans hbal) (by positivity)
       _ = D * ((Fintype.card V : ℝ) * G.minDegree) := by ring
       _ ≤ D * (2 * G.edgeFinset.card) := mul_le_mul_of_nonneg_left havg hD

end
end Alon803

open Filter Finset Real SimpleGraph Alon803 in
open scoped BigOperators Classical in
theorem OMA.solution : type_of% @Erdos803.erdos_803.variants.alon := by
  refine ⟨2000, fun D hD => ?_⟩
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (32 * D) (by norm_num : (1 : ℝ) < 2)
  let K₀ := max 32 (32 * (t + 1) ^ 2)
  refine eventually_atTop.mpr ⟨2 ^ K₀, fun n hn => ?_⟩
  let K := Nat.log 2 n; have hK₀ : K₀ ≤ K := Nat.le_log_of_pow_le (by decide) hn
  have hK : 32 ≤ K := (le_max_left _ _).trans hK₀; have hKt : 32 * (t + 1) ^ 2 ≤ K := (le_max_right _ _).trans hK₀
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hN : 2 ^ K ≤ n := Nat.pow_log_le_self 2 hnpos.ne'
  have hnUpper : n ≤ 2 ^ (K + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hK4 : 4 ≤ K := by omega
  let _ : ∀ i : I K, Nonempty (B K i) := fun _ => ⟨⟨0, by positivity⟩⟩
  have hA : Fintype.card (L n) ≤ 2 ^ (K + 1) := by simp only [L, Fintype.card_fin]; omega
  have hB : Fintype.card (Sigma (B K)) ≤ 2 ^ (K + 1) := (card_right K n hK4 hN).trans (by omega)
  obtain ⟨g, hg⟩ := exists_good (A := L n) (B K) n hK hA hB fun i => by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp i.2.property).1
  let f : (L n ⊕ Sigma (B K)) ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_sum, Fintype.card_fin]; have := card_right K n hK4 hN; omega))
  refine ⟨(choiceGraph (B K) g).map f, ?_, fun H hbal => ?_⟩
  · rw [← Subgraph.edgeSet_top, ← orientedEdges_card (B K) g f (⊤ : ((choiceGraph (B K) g).map f).Subgraph)]
    let app (j : L n × I K) : L n × Sigma (B K) := (j.1, ⟨j.2, g j⟩)
    have himg : (univ : Finset (L n × I K)).image app = orientedEdges (B K) g f ⊤ := by
      ext e; constructor
      · intro he; obtain ⟨_, _, rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_univ _, Subgraph.top_adj.mpr (map_adj_apply.mpr rfl)⟩
      · intro he; refine mem_image.mpr ⟨(e.1, e.2.1), mem_univ _, ?_⟩
        have hs : g (e.1, e.2.1) = e.2.2 := SimpleGraph.map_adj_apply.mp (mem_filter.mp he).2.adj_sub
        rcases e with ⟨a, i, b⟩; change (a, (⟨i, g (a, i)⟩ : Sigma (B K))) = (a, ⟨i, b⟩); rw [hs]
    rw [← himg, card_image_of_injOn fun _ _ _ _ h => congrArg (fun e : L n × Sigma (B K) => (e.1, e.2.1)) h,
      card_univ, Fintype.card_prod, Nat.cast_mul]
    exact enough_edges K n hK hN hnUpper
  let m := H.verts.ncard
  have hmN : m ≤ n := by simpa only [m, Nat.card_eq_fintype_card, Fintype.card_fin] using Set.ncard_le_card H.verts
  have hlogD : 0 ≤ log D := (log_pos hD).le
  change (H.edgeSet.ncard : ℝ) ≤ 2000 * ((m : ℝ) * √(log (m : ℝ)) + log D)
  by_cases hm2 : m < 2
  · have hcard := H.coe.card_edgeFinset_le_card_choose_two
    rw [coe_edgeFinset_card, Set.fintypeCard_eq_ncard, Nat.choose_eq_zero_of_lt hm2] at hcard
    rw [Nat.le_zero.mp hcard, Nat.cast_zero]; positivity
  have hm : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let F := orientedEdges (B K) g f H
  let P : Finset (L n) := univ.filter fun a => f (.inl a) ∈ H.verts
  let Q : Finset (Sigma (B K)) := univ.filter fun b => f (.inr b) ∈ H.verts
  have hEc : F.card = H.edgeSet.ncard := orientedEdges_card (B K) g f H
  have hP : P.card ≤ m := by
    dsimp [m]; rw [Set.ncard_eq_toFinset_card H.verts]
    exact card_le_card_of_injOn (fun a => f (.inl a)) (fun a ha => by simpa [P] using ha)
      fun _ _ _ _ h => Sum.inl.inj (f.injective h)
  have hQ : Q.card ≤ m := by
    dsimp [m]; rw [Set.ncard_eq_toFinset_card H.verts]
    exact card_le_card_of_injOn (fun b => f (.inr b)) (fun b hb => by simpa [Q] using hb)
      fun _ _ _ _ h => Sum.inr.inj (f.injective h)
  have hgood := hg m (Finset.mem_Icc.mpr ⟨hm, hmN⟩) P Q hP hQ
  have hreal {e : L n × Sigma (B K)} (he : e ∈ F) : g (e.1, e.2.1) = e.2.2 :=
    SimpleGraph.map_adj_apply.mp (mem_filter.mp he).2.adj_sub
  have hsub {e : L n × Sigma (B K)} (he : e ∈ F) : e ∈ edges (B K) g P Q :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.fst_mem⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.snd_mem⟩⟩, hreal he⟩
  rw [← hEc]
  by_cases hsmall : m ≤ cutoff K
  · have hbound : (F.card : ℝ) ≤ 32 * (m : ℝ) := by
      exact_mod_cast (card_le_card fun _ he => hsub he).trans (hgood.1 hsmall)
    have hsqrt : (1 / 2 : ℝ) ≤ √(log (m : ℝ)) :=
      le_sqrt_of_sq_le (by
        have h : log 2 ≤ log (m : ℝ) := log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m))
        linarith only [log_two_gt_d9, h])
    linarith only [hbound, mul_le_mul_of_nonneg_left hsqrt hmR.le, hlogD]
  let r := threshold K; let J := Ico (K / 2) (K - 4)
  let q := Nat.log 2 m - t; let p := Nat.log 2 m + r + 1
  let T := univ.filter fun b : Sigma (DyadicBlock J) => b.1.2.val < q
  let M := univ.filter fun i : DyadicIndex J => q ≤ i.2.val ∧ i.2.val < p
  let U := univ.filter fun b : Sigma (DyadicBlock J) => p ≤ b.1.2.val
  have hlarge : ((F.filter fun e => e.2 ∈ U).card : ℝ) ≤ (r : ℝ) * m := by
    exact_mod_cast (card_le_card fun e he => by
      obtain ⟨heF, heU⟩ := mem_filter.mp he
      have he' := mem_filter.mp (hsub heF); have hmem := mem_product.mp he'.1
      have hshift : (Nat.log 2 m).succ + r ≤ e.2.1.2.val := by have := (mem_filter.mp heU).2; omega
      have hlen := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hmem.1, mem_filter.mpr ⟨hmem.2, ?_⟩⟩, he'.2⟩
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ hlen).trans (by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hshift)).trans
      (hgood.2 (Nat.lt_of_not_ge hsmall))
  have hTbudget : 4 * D * (T.card : ℝ) ≤ m := by
    by_cases htl : t ≤ Nat.log 2 m
    · have hcard : (T.card : ℝ) ≤ 8 * (2 : ℝ) ^ (Nat.log 2 m - t) := by exact_mod_cast tiny_card J q
      have hp : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
      calc _ ≤ 4 * D * (8 * (2 : ℝ) ^ (Nat.log 2 m - t)) := mul_le_mul_of_nonneg_left hcard (by positivity)
           _ = (32 * D) * (2 : ℝ) ^ (Nat.log 2 m - t) := by ring
           _ ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ (Nat.log 2 m - t) := mul_le_mul_of_nonneg_right ht.le (by positivity)
           _ = (2 : ℝ) ^ Nat.log 2 m := by rw [← pow_add, Nat.add_sub_of_le htl]
           _ ≤ _ := hp
    · have ht0 : T = ∅ := by simp [T, q, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge htl)]
      simp [ht0]
  have hdeg (b : Sigma (B K)) (_ : b ∈ T) : ((F.filter fun e => e.2 = b).card : ℝ) * m ≤ D * (2 * F.card) := by
    by_cases hb : f (.inr b) ∈ H.verts
    · let v : H.verts := ⟨f (.inr b), hb⟩
      let toN (e : ↥(F.filter fun e => e.2 = b)) : H.coe.neighborSet v :=
        let he := mem_filter.mp e.property
        have hsym := (mem_filter.mp he.1).2.symm
        ⟨⟨f (.inl e.val.1), (mem_filter.mp he.1).2.fst_mem⟩, by
          show H.Adj (f (.inr b)) (f (.inl e.val.1))
          rw [he.2] at hsym; exact hsym⟩
      have hiN : Function.Injective toN := fun e e' h => Subtype.ext (Prod.ext
        (Sum.inl.inj (f.injective (congrArg (fun p : H.coe.neighborSet v => p.val.val) h)))
        ((mem_filter.mp e.property).2.trans (mem_filter.mp e'.property).2.symm))
      have hfiber : ((F.filter fun e => e.2 = b).card : ℝ) ≤ (H.coe.neighborSet v).ncard := by
        exact_mod_cast (by simpa only [Fintype.card_coe, Set.fintypeCard_eq_ncard] using
          Fintype.card_le_of_injective toN hiN : (F.filter fun e => e.2 = b).card ≤ (H.coe.neighborSet v).ncard)
      have havg := deg_bound H.coe (by linarith) hbal v
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, coe_edgeFinset_card, ← hEc] at havg
      rw [mul_comm _ (m : ℝ)]; exact (mul_le_mul_of_nonneg_left hfiber hmR.le).trans havg
    · have hz : (F.filter fun e => e.2 = b) = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
        obtain ⟨heF, rfl⟩ := mem_filter.mp he; exact hb (mem_filter.mp heF).2.snd_mem
      rw [hz]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  let FT := F.filter fun e => e.2 ∈ T
  let FM := F.filter fun e => e.2.1 ∈ M
  let FU := F.filter fun e => e.2 ∈ U
  have hcards : F.card ≤ FT.card + (FM.card + FU.card) := (card_le_card fun e he => by
    have : e.2 ∈ T ∨ e.2.1 ∈ M ∨ e.2 ∈ U := by simp only [T, M, U, mem_filter, mem_univ, true_and]; omega
    simpa [FT, FM, FU, mem_union, mem_filter, he] using this).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have htotal : (F.card : ℝ) ≤ (FT.card : ℝ) + ((FM.card : ℝ) + FU.card) := by exact_mod_cast hcards
  have htiny : (FT.card : ℝ) ≤ F.card / 2 := by
    have hcard : ((F.filter fun e => e.2 ∈ T).card : ℝ) ≤ T.card * (D * (2 * F.card) / m) := by
      rw [← sum_card_fiberwise_eq_card_filter F T Prod.snd, Nat.cast_sum]
      exact (sum_le_sum fun b hb => (le_div_iff₀ hmR).2 (hdeg b hb)).trans_eq (by simp)
    rw [← mul_div_assoc] at hcard
    have hscaled := (le_div_iff₀ hmR).1 hcard
    have hbudget := mul_le_mul_of_nonneg_right hTbudget (by positivity : (0 : ℝ) ≤ F.card)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2; apply le_of_mul_le_mul_right _ hmR; nlinarith only [hscaled, hbudget]
  have hmids : FM.card ≤ P.card * M.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun e => (e.1, e.2.1)) (fun e he => ?_) (fun e he f' hf' h => ?_)
    · have he' := mem_filter.mp (mem_coe.mp he)
      exact mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he'.1).2.fst_mem⟩, he'.2⟩)
    · have ha : e.1 = f'.1 := congrArg (fun x : L n × I K => x.1) h
      have hb : e.2.1 = f'.2.1 := congrArg (fun x : L n × I K => x.2) h
      have h1 := hreal (mem_filter.mp (mem_coe.mp he)).1
      have h2 := hreal (mem_filter.mp (mem_coe.mp hf')).1
      rcases e with ⟨a, i, b⟩; rcases f' with ⟨a', i', b'⟩
      dsimp at ha hb h1 h2; subst a' i'; rw [h1.symm.trans h2]
  have hmid : (FM.card : ℝ) ≤ m * M.card :=
    (by exact_mod_cast hmids : (FM.card : ℝ) ≤ (P.card : ℝ) * M.card).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by positivity))
  have hsplit : (F.card : ℝ) ≤ 2 * m * ((M.card : ℝ) + r) := by change (FU.card : ℝ) ≤ r * m at hlarge; nlinarith only [htotal, htiny, hmid, hlarge]
  have hMreal : (M.card : ℝ) ≤ 8 * ((t : ℝ) + r + 1) := by
    exact_mod_cast (middle_card J q p).trans (Nat.mul_le_mul_left _ (by dsimp [p, q]; omega))
  obtain ⟨hr, htlog⟩ := threshold_le_log K m t hK hKt (Nat.lt_of_not_ge hsmall)
  have hrt : (r : ℝ) ≤ 80 * √(log (m : ℝ)) := by
    simpa only [r, threshold, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hr
  have he := mul_le_mul_of_nonneg_left (by linarith only [hMreal, hrt, htlog] : (M.card : ℝ) + r ≤ 728 * √(log (m : ℝ)))
    (by positivity : 0 ≤ 2 * (m : ℝ))
  linarith only [hsplit, he, (by positivity : 0 ≤ (m : ℝ) * √(log (m : ℝ))), hlogD]
