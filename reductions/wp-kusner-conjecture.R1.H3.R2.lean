import OMAReductions.R_wp_kusner_conjecture_R1

/-!
An axis-parallel edge forces every other vertex onto its coordinate midplane.
Deleting that coordinate then embeds all but the two endpoints isometrically
in one dimension less. Thus above the base dimension only configurations
without an axis-parallel edge need an independent bound. The coordinate-level
rank bound and its equality condition settle every configuration with at most
2d non-base levels, including all sets with at most three levels per coordinate.
-/

namespace OMA.R_wp_kusner_conjecture_R1_H3_R2

open OMA.S_wp_kusner_conjecture
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset (Fin 5 → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
    10 < ∑ i, ((S.image (fun x => x i)).card - 1) → S.card ≤ 10

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ S : Finset (Fin d → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin d, ∃ j ≠ i, a j ≠ b j) →
    2*d < ∑ i, ((S.image (fun x => x i)).card - 1) →
    S.card ≤ 2 * d

/-- The sum of distances to a finite nonempty sample on a line cannot take the
same value at three distinct sample levels. The middle sample gives strict
inequality in the convex chord estimate. -/
lemma line_levels {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ)
    (h : ∀ x y, (∑ z, |v x - v z|) = ∑ z, |v y - v z|) :
    (Finset.univ.image v).card ≤ 2 := by
  classical
  let L := Finset.univ.image v
  have hn : L.Nonempty := Finset.univ_nonempty.image v
  let a := L.min' hn
  let c := L.max' hn
  by_contra! hcard
  change 2 < L.card at hcard
  have mid : ∃ b ∈ L, b ≠ a ∧ b ≠ c := by
    by_contra! hall
    have sub : L ⊆ {a,c} := by
      intro b hb
      by_cases eq : b = a
      · simp [eq]
      · simp [hall b hb eq]
    have hc := Finset.card_le_card sub
    have hp : ({a,c} : Finset ℝ).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    omega
  obtain ⟨b,hb,hba,hbc⟩ := mid
  have hab : a < b := lt_of_le_of_ne (L.min'_le _ hb) hba.symm
  have hbc' : b < c := lt_of_le_of_ne (L.le_max' _ hb) hbc
  obtain ⟨A,_,hA⟩ := Finset.mem_image.mp (L.min'_mem hn)
  obtain ⟨B,_,hB⟩ := Finset.mem_image.mp hb
  obtain ⟨C,_,hC⟩ := Finset.mem_image.mp (L.max'_mem hn)
  have chord (z : α) : (c-a)*|b-v z| ≤ (c-b)*|a-v z| + (b-a)*|c-v z| := by
    have e : (c-a)*(b-v z) = (c-b)*(a-v z) + (b-a)*(c-v z) := by ring
    calc (c-a)*|b-v z| = |(c-a)*(b-v z)| := by
           rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ c-a)]
         _ ≤ _ := by
           rw [e]
           simpa [abs_mul, abs_of_pos (sub_pos.mpr hab), abs_of_pos (sub_pos.mpr hbc')] using
             abs_add_le ((c-b)*(a-v z)) ((b-a)*(c-v z))
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun z _ => chord z)
    (Exists.intro B ⟨Finset.mem_univ _, by
      rw [hB,sub_self,abs_zero,mul_zero]
      positivity⟩)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at strict
  have ab := h A B
  have cb := h C B
  rw [hA,hB] at ab
  rw [hC,hB] at cb
  rw [ab,cb] at strict
  linarith

/-- One constant and one indicator per non-base coordinate level suffice to
distinguish all the rows of a positive equilateral distance matrix. -/
lemma level_bounds {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) :
    S.card ≤ 1 + ∑ i, ((S.image (fun x => x i)).card - 1) ∧
    (S.card = 1 + ∑ i, ((S.image (fun x => x i)).card - 1) →
      ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 2) := by
  classical
  by_cases hr : 0 < r
  swap
  · have h := OMA.R_wp_kusner_conjecture_R1.card_le_one_of_nonpos S r (le_of_not_gt hr) he
    refine ⟨by omega, fun _ i => ?_⟩
    exact (Finset.card_image_le.trans h).trans (by decide)
  obtain hEmpty | ⟨b, hb⟩ := S.eq_empty_or_nonempty
  · simp [hEmpty]
  let levels (i : Fin d) := S.image (fun x => x i)
  let I := Option ((i : Fin d) × ↥((levels i).erase (b i)))
  let row (x : S) : I → ℝ := fun k => match k with
    | none => 1
    | some ⟨i,t⟩ => if x.val i = t.val then 1 else 0
  have li : LinearIndependent ℝ row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc y
    have atCol (k : I) : ∑ x, c x * row x k = 0 := by
      simpa [Finset.sum_apply] using congrFun hc k
    have total : ∑ x, c x = 0 := by simpa [row] using atCol none
    have fiber (i : Fin d) (t : ℝ) (ht : t ∈ (levels i).erase (b i)) :
        ∑ x : S, (if x.val i = t then c x else 0) = 0 := by
      simpa [row, mul_ite] using atCol (some ⟨i, ⟨t,ht⟩⟩)
    have coord (i : Fin d) : ∑ x : S, c x * |x.val i - y.val i| = 0 := by
      let f (t : ℝ) := |t - y.val i|
      let L := (levels i).erase (b i)
      have expand (x : S) : f (x.val i) = f (b i) +
          ∑ t ∈ L, if x.val i = t then f t - f (b i) else 0 := by
        by_cases h : x.val i = b i
        · simp [h, L]
        · have hx : x.val i ∈ L := Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ x.property⟩
          simp [hx]
      change ∑ x : S, c x * f (x.val i) = 0
      simp_rw [expand, mul_add, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, total, zero_mul, zero_add, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t ht
      simpa only [ite_mul, zero_mul, Finset.sum_mul] using
        congrArg (fun z : ℝ => z * (f t - f (b i))) (fiber i t ht)
    have weighted : ∑ x : S, c x * l1dist x.val y.val = 0 := by
      simp_rw [l1dist, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => coord i
    have each (x : S) : l1dist x.val y.val = if x = y then 0 else r := by
      split_ifs with h
      · simp [h,l1dist]
      · exact he _ x.property _ y.property (fun e => h (Subtype.ext e))
    simp_rw [each, mul_ite, mul_zero] at weighted
    have eq (x : S) : (if x = y then 0 else c x * r) =
        c x * r - (if x = y then c x * r else 0) := by split <;> simp
    simp_rw [eq] at weighted
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total] at weighted
    simpa [hr.ne', mul_eq_zero] using weighted
  have bound := li.fintype_card_le_finrank
  have hm (i : Fin d) : b i ∈ levels i := Finset.mem_image_of_mem _ hb
  refine ⟨?_, ?_⟩
  · simpa [I, Module.finrank_pi, Fintype.card_sigma, Finset.card_erase_of_mem, hm,
      levels, Nat.add_comm] using bound
  intro sat
  have full := li.span_eq_top_of_card_eq_finrank' (by
    simpa [I, Module.finrank_pi, Fintype.card_sigma, Finset.card_erase_of_mem, hm,
      levels, Nat.add_comm] using sat)
  let f (i : Fin d) (t : ℝ) := ∑ y : S, |t - y.val i|
  have const (x : S) : ∑ i, f i (x.val i) = ∑ i, f i (b i) := by
    have same (z : S) : ∑ i, f i (z.val i) = (S.card-1 : ℕ)*r := by
      unfold f
      rw [Finset.sum_comm]
      have each (y : S) : (∑ i, |z.val i-y.val i|) = if y = z then 0 else r := by
        split_ifs with e
        · simp [e]
        · exact he _ z.property _ y.property (fun eq => e (Subtype.ext eq.symm))
      simp_rw [each]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
      simp [Finset.sum_ite, Finset.filter_true_of_mem, Finset.card_erase_of_mem]
    exact (same x).trans (same ⟨b,hb⟩).symm
  let weight (k : I) : ℝ := match k with
    | none => 0
    | some ⟨i,t⟩ => f i t.val - f i (b i)
  let form : (I → ℝ) →ₗ[ℝ] ℝ := ∑ k, weight k • LinearMap.proj k
  have van (x : S) : form (row x) = 0 := by
    change (∑ k : I, weight k • LinearMap.proj k : (I → ℝ) →ₗ[ℝ] ℝ) (row x) = 0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [weight, row, zero_add, mul_ite, mul_one, mul_zero]
    have term (i : Fin d) : (∑ j : ↥((levels i).erase (b i)),
        if x.val i = j.val then f i j.val - f i (b i) else 0) =
        f i (x.val i) - f i (b i) := by
      rw [Finset.sum_coe_sort _ (fun t : ℝ => if x.val i = t then f i t - f i (b i) else 0)]
      by_cases e : x.val i = b i
      · simp [e]
      · have hx : x.val i ∈ (levels i).erase (b i) :=
          Finset.mem_erase.mpr ⟨e, Finset.mem_image_of_mem _ x.property⟩
        simp [hx]
    simp_rw [term]
    rw [Finset.sum_sub_distrib, const, sub_self]
  have incl : Submodule.span ℝ (Set.range row) ≤ LinearMap.ker form :=
    Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact van x)
  rw [full] at incl
  have wzero (k : I) : weight k = 0 := by
    have hv : form (Pi.single k 1) = 0 := incl (Submodule.mem_top)
    have aux : (∑ j : I, if j = k then weight j else 0) = weight k := by
      rw [Finset.sum_eq_single k] <;> simp_all
    rw [← aux]
    simpa [form, Pi.single_apply] using hv
  have fixed (x : S) (i : Fin d) : f i (x.val i) = f i (b i) := by
    by_cases e : x.val i = b i
    · rw [e]
    · exact sub_eq_zero.mp (wzero (some ⟨i, ⟨x.val i, Finset.mem_erase.mpr
        ⟨e, Finset.mem_image_of_mem _ x.property⟩⟩⟩))
  intro i
  let : Nonempty ↥S := ⟨⟨b,hb⟩⟩
  have hh := line_levels (fun x : S => x.val i) (fun x y => (fixed x i).trans (fixed y i).symm)
  have images : Finset.univ.image (fun x : S => x.val i) = S.image (fun x => x i) := by
    ext t
    simp
  rwa [images] at hh

/-- With at most two levels on each coordinate, there are at most d+1 points. -/
lemma binary_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (hb : ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 2) : S.card ≤ d+1 := by
  have h := (level_bounds S r he).1
  have h' : (∑ i : Fin d, ((S.image (fun x => x i)).card - 1)) ≤ ∑ _ : Fin d, 1 :=
    Finset.sum_le_sum fun i _ => by have := hb i; omega
  simp at h'
  omega

/-- The endpoint of the level-count bound already suffices for Kusner's inequality. -/
lemma budget_bound {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (hc : (∑ i, ((S.image (fun x => x i)).card - 1)) ≤ 2*d) : S.card ≤ 2*d := by
  obtain ⟨le, rigidity⟩ := level_bounds S r he
  by_contra! large
  have binary := rigidity (by omega)
  have := binary_bound S r he binary
  omega

/-- In positive dimension, any equilateral set with at most three levels per
coordinate has at most twice the dimension many points. -/
lemma ternary_bound {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (ht : ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 3) : S.card ≤ 2*d := by
  apply budget_bound hd S r he
  calc
    _ ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum fun i _ => by have := ht i; omega
    _ = _ := by simp [Nat.mul_comm]

lemma split_dist {n : ℕ} (i : Fin (n+1)) (x y : Fin (n+1) → ℝ) :
    l1dist x y = |x i - y i| + l1dist (i.removeNth x) (i.removeNth y) := by
  exact Fin.sum_univ_succAbove _ i

lemma axis_step {n : ℕ} (S : Finset (Fin (n+1) → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (a b : Fin (n+1) → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (i : Fin (n+1)) (haxis : ∀ j, j ≠ i → a j = b j)
    (ih : ∀ T : Finset (Fin n → ℝ),
      (∃ s : ℝ, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → l1dist x y = s) → T.card ≤ 2*n) :
    S.card ≤ 2*(n+1) := by
  classical
  have hi : a i ≠ b i := fun h => hne (funext fun j =>
    if hj : j = i then hj ▸ h else haxis j hj)
  have hp : i.removeNth a = i.removeNth b :=
    funext fun j => haxis _ (Fin.succAbove_ne i j)
  let T := (S.erase a).erase b
  have mid (x) (hx : x ∈ T) : 2 * x i = a i + b i := by
    obtain ⟨hxb, hxa, hxS⟩ := Finset.mem_erase.mp hx |>.imp_right Finset.mem_erase.mp
    have A := he x hxS a ha hxa
    have B := he x hxS b hb hxb
    rw [split_dist i x a, hp] at A
    rw [split_dist i x b] at B
    have e : |x i - a i| = |x i - b i| := by linarith
    rcases abs_eq_abs.mp e with h | h
    · exact (hi (by linarith)).elim
    · linarith
  have inj : Set.InjOn (fun x : Fin (n+1) → ℝ => i.removeNth x) (T : Set (Fin (n+1) → ℝ)) := by
    intro x hx y hy h
    funext j
    by_cases hj : j = i
    · subst j
      linarith [mid x hx, mid y hy]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun h k
  have bound := ih (T.image (fun x : Fin (n+1) → ℝ => i.removeNth x)) (by
    refine ⟨r, ?_⟩
    intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have incl : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have h := he x (incl hx) y (incl hy) (fun h => huv (congrArg _ h))
    have eqi : x i = y i := by linarith [mid x hx, mid y hy]
    simpa [split_dist i x y, eqi] using h)
  rw [Finset.card_image_of_injOn inj] at bound
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  dsimp [T] at bound
  rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha] at bound
  omega

theorem main : H1 → H2 → OMA.R_wp_kusner_conjecture_R1.H3 := by
  classical
  intro base generic d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro S hS
    by_cases high : 10 < ∑ i, ((S.image (fun x => x i)).card - 1)
    · exact base S hS high
    · obtain ⟨r, he⟩ := hS
      exact budget_bound (by decide) S r he (le_of_not_gt high)
  | succ n hn ih =>
    intro S hS
    by_cases hg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin (n+1), ∃ j ≠ i, a j ≠ b j
    · by_cases hcut : 2*(n+1) < ∑ i, ((S.image (fun x => x i)).card - 1)
      · exact generic _ (by omega) S hS hg hcut
      · obtain ⟨r, he⟩ := hS
        exact budget_bound (by omega) S r he (le_of_not_gt hcut)
    · push Not at hg
      obtain ⟨a, ha, b, hb, hne, i, haxis⟩ := hg
      obtain ⟨r, he⟩ := hS
      exact axis_step S r he a b ha hb hne i haxis ih

end OMA.R_wp_kusner_conjecture_R1_H3_R2
