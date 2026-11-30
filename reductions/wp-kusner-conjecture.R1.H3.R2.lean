import OMAReductions.R_wp_kusner_conjecture_R1

/-!
An axis-parallel edge forces every other vertex onto its coordinate midplane.
Deleting that coordinate then embeds all but the two endpoints isometrically
in one dimension less. Thus above the base dimension only configurations
without an axis-parallel edge need an independent bound.
-/

namespace OMA.R_wp_kusner_conjecture_R1_H3_R2

open OMA.S_wp_kusner_conjecture

def H1 : Prop :=
  ∀ S : Finset (Fin 5 → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 10

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ S : Finset (Fin d → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin d, ∃ j ≠ i, a j ≠ b j) →
    S.card ≤ 2 * d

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
    · exact generic _ (by omega) S hS hg
    · push Not at hg
      obtain ⟨a, ha, b, hb, hne, i, haxis⟩ := hg
      obtain ⟨r, he⟩ := hS
      exact axis_step S r he a b ha hb hne i haxis ih

end OMA.R_wp_kusner_conjecture_R1_H3_R2
