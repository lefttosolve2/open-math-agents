import OMAReductions.R_wp_kusner_conjecture_R1

/-!
An axis-parallel edge forces every other vertex onto its coordinate midplane.
Deleting that coordinate then embeds all but the two endpoints isometrically
in one dimension less. Thus above the base dimension only configurations
without an axis-parallel edge need an independent bound. The coordinate-level
rank bound also settles every configuration with fewer than 2d non-base levels.
-/

namespace OMA.R_wp_kusner_conjecture_R1_H3_R2

open OMA.S_wp_kusner_conjecture
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset (Fin 5 → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 10

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ S : Finset (Fin d → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin d, ∃ j ≠ i, a j ≠ b j) →
    2*d ≤ ∑ i, ((S.image (fun x => x i)).card - 1) →
    S.card ≤ 2 * d

/-- One constant and one indicator per non-base coordinate level suffice to
distinguish all the rows of a positive equilateral distance matrix. -/
lemma level_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) :
    S.card ≤ 1 + ∑ i, ((S.image (fun x => x i)).card - 1) := by
  classical
  by_cases hr : 0 < r
  swap
  · have h := OMA.R_wp_kusner_conjecture_R1.card_le_one_of_nonpos S r (le_of_not_gt hr) he
    omega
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
  simpa [I, Module.finrank_pi, Fintype.card_sigma, Finset.card_erase_of_mem, hm,
    levels, Nat.add_comm] using bound

/-- With at most two levels on each coordinate, there are at most d+1 points. -/
lemma binary_bound {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (hb : ∀ i : Fin d, (S.image (fun x => x i)).card ≤ 2) : S.card ≤ d+1 := by
  have h := level_bound S r he
  have h' : (∑ i : Fin d, ((S.image (fun x => x i)).card - 1)) ≤ ∑ _ : Fin d, 1 :=
    Finset.sum_le_sum fun i _ => by have := hb i; omega
  simp at h'
  omega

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
  | base => exact base
  | succ n hn ih =>
    intro S hS
    by_cases hg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin (n+1), ∃ j ≠ i, a j ≠ b j
    · by_cases hcut : 2*(n+1) ≤ ∑ i, ((S.image (fun x => x i)).card - 1)
      · exact generic _ (by omega) S hS hg hcut
      · obtain ⟨r, he⟩ := hS
        have := level_bound S r he
        omega
    · push Not at hg
      obtain ⟨a, ha, b, hb, hne, i, haxis⟩ := hg
      obtain ⟨r, he⟩ := hS
      exact axis_step S r he a b ha hb hne i haxis ih

end OMA.R_wp_kusner_conjecture_R1_H3_R2
