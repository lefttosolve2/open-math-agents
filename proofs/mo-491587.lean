import OMAStatements.S_mo_491587

open OMA.S_mo_491587

namespace OMA.P_mo_491587

lemma add_zero (C : CurvePic) (a : C.Pic) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

lemma shift (C : CurvePic) (a b : C.Pic) :
    C.add a (C.add (C.neg a) b) = b := by
  rw [← C.add_assoc, C.add_neg, C.zero_add]

lemma inv_twist {C : CurvePic} (E : Rank2Bundle C) (N : C.Pic) :
    hartshorneInv (twist E N) = hartshorneInv E - 2 * C.deg N := by
  simp only [hartshorneInv, bundleDeg, twist, C.deg_add]
  omega

lemma min_deg {C : CurvePic} {E : Rank2Bundle C} {N : C.Pic}
    (h : IsNormalized (twist E N)) {K : C.Pic} (hK : E.HasTwistSec K) :
    C.deg N ≤ C.deg K := by
  by_contra! hn
  apply h.2 (C.add (C.neg N) K)
  · rw [C.deg_add, C.deg_neg]
    omega
  · change E.HasTwistSec (C.add N (C.add (C.neg N) K))
    rwa [shift]

lemma part1 : Part1 := by
  intro C E
  refine ⟨?_, ?_, ?_⟩
  · intro N₁ N₂ h₁ h₂
    have sec (N : C.Pic) (h : IsNormalized (twist E N)) : E.HasTwistSec N := by
      simpa only [twist, add_zero] using h.1
    have hd := le_antisymm (min_deg h₁ (sec N₂ h₂)) (min_deg h₂ (sec N₁ h₁))
    exact ⟨hd, by rw [inv_twist, inv_twist, hd]⟩
  · intro N M h
    refine ⟨C.add (C.neg M) N, ?_, ?_⟩
    · simpa only [IsNormalized, twist, C.add_assoc, shift, ← C.add_assoc M (C.neg M),
        C.add_neg, C.zero_add] using h
    · rw [inv_twist, inv_twist, inv_twist, C.deg_add, C.deg_neg]
      omega
  · intro N h
    rw [inv_twist, C.deg_neg]
    refine ⟨by simp [hartshorneInv] <;> omega, ?_⟩
    intro L hL
    have hm := min_deg h hL
    rw [C.deg_neg] at hm
    unfold hartshorneInv
    omega

lemma inv_pull {C B : CurvePic} {f : CurveMorphism C B}
    {E : Rank2Bundle C} {F : Rank2Bundle B} (h : IsPullbackBundle f E F) :
    hartshorneInv F = (f.degMap : ℤ) * hartshorneInv E := by
  simp only [hartshorneInv, bundleDeg, h.1, f.deg_pull, mul_neg]

lemma part2 : Part2 := by
  intro C B f E F hn hp
  have hs := hp.2 C.zero hn.1
  rw [f.pull_zero] at hs
  refine ⟨hs, ?_⟩
  intro M hm
  have hd := min_deg hm hs
  rw [B.deg_zero] at hd
  have he := inv_pull hp
  rw [inv_twist, he]
  refine ⟨hd, by omega, by omega, ⟨-B.deg M, by omega⟩, ?_⟩
  constructor
  · intro h
    refine ⟨hs, fun L hL hS => ?_⟩
    have := min_deg hm hS
    omega
  · intro h
    have hS : F.HasTwistSec M := by simpa only [twist, add_zero] using hm.1
    by_contra! hh
    exact h.2 M (by omega) hS

lemma twist_decomp (C : CurvePic) (A B N : C.Pic) :
    twist (decompBundle A B) N = decompBundle (C.add A N) (C.add B N) := by
  unfold twist decompBundle
  dsimp only
  have det : C.add (C.add A B) (C.add N N) = C.add (C.add A N) (C.add B N) := by
    simp only [C.add_assoc]
    apply congrArg (C.add A)
    calc
      C.add B (C.add N N) = C.add (C.add B N) N := (C.add_assoc B N N).symm
      _ = C.add (C.add N B) N := congrArg (fun x => C.add x N) (C.add_comm B N)
      _ = C.add N (C.add B N) := C.add_assoc N B N
  simp only [det, C.add_assoc]

lemma norm_decomp {C : CurvePic} {A B : C.Pic}
    (ha : C.deg A ≤ 0) (hb : C.deg B ≤ 0) (hs : C.HasSec A ∨ C.HasSec B) :
    IsNormalized (decompBundle A B) := by
  refine ⟨by simpa only [decompBundle, add_zero] using hs, ?_⟩
  intro L hl h
  rcases h with h | h
  · have h' := C.deg_nonneg_of_hasSec _ h
    rw [C.deg_add] at h'
    omega
  · have h' := C.deg_nonneg_of_hasSec _ h
    rw [C.deg_add] at h'
    omega

lemma norm_first {C : CurvePic} {A B : C.Pic} (h : C.deg B ≤ C.deg A) :
    IsNormalized (twist (decompBundle A B) (C.neg A)) := by
  rw [twist_decomp, C.add_neg]
  apply norm_decomp (by simp [C.deg_zero]) _ (Or.inl C.hasSec_zero)
  rw [C.deg_add, C.deg_neg]
  omega

lemma pull_decomp {C B : CurvePic} (f : CurveMorphism C B) (A D : C.Pic) :
    IsPullbackBundle f (decompBundle A D) (decompBundle (f.pull A) (f.pull D)) := by
  refine ⟨(f.pull_add A D).symm, ?_⟩
  intro L h
  change B.HasSec (B.add (f.pull A) (f.pull L)) ∨ B.HasSec (B.add (f.pull D) (f.pull L))
  rw [← f.pull_add, ← f.pull_add]
  exact h.imp (f.hasSec_pull _) (f.hasSec_pull _)

lemma norm_pulled {C B : CurvePic} (f : CurveMorphism C B) (D : C.Pic)
    (h : C.deg D ≤ 0) : IsNormalized (decompBundle (f.pull C.zero) (f.pull D)) := by
  rw [f.pull_zero]
  apply norm_decomp (by simp [B.deg_zero]) _ (Or.inl B.hasSec_zero)
  rw [f.deg_pull]
  have hp := Int.mul_nonneg (show 0 ≤ (f.degMap : ℤ) by omega)
    (show 0 ≤ -C.deg D by omega)
  rw [mul_neg] at hp
  omega

lemma part3 : Part3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro C A B
    by_cases h : C.deg B ≤ C.deg A
    · refine ⟨C.neg A, norm_first h, ?_⟩
      rw [inv_twist, abs_of_nonneg (by omega), C.deg_neg]
      simp only [hartshorneInv, bundleDeg, decompBundle, C.deg_add]
      omega
    · refine ⟨C.neg B, ?_, ?_⟩
      · rw [twist_decomp, C.add_neg]
        apply norm_decomp _ (by simp [C.deg_zero]) (Or.inr C.hasSec_zero)
        rw [C.deg_add, C.deg_neg]
        omega
      · rw [inv_twist, abs_of_nonpos (by omega), C.deg_neg]
        simp only [hartshorneInv, bundleDeg, decompBundle, C.deg_add]
        omega
  · intro C B f A D h
    dsimp only
    refine ⟨norm_first h, ?_, ?_, ?_⟩
    · rw [twist_decomp]
      exact pull_decomp f _ _
    · rw [C.add_neg]
      apply norm_pulled
      rw [C.deg_add, C.deg_neg]
      omega
    · rw [twist_decomp]
      exact inv_pull (pull_decomp f _ _)
  · intro B f e he
    dsimp only
    have h₁ : IsNormalized (hirzebruchBundle e) :=
      norm_decomp (by change (0 : ℤ) ≤ 0; omega) (by change -e ≤ 0; omega)
        (Or.inl projLinePic.hasSec_zero)
    have h₂ : hartshorneInv (hirzebruchBundle e) = e := by
      change -(0 + -e) = e
      omega
    have hp := pull_decomp f (projLineO 0) (projLineO (-e))
    have hi := inv_pull hp
    rw [show hartshorneInv (decompBundle (projLineO 0) (projLineO (-e))) = e from h₂] at hi
    refine ⟨h₁, h₂, hp, norm_pulled f _ (by change -e ≤ 0; omega), hi, ?_⟩
    intro hd
    simpa [hd] using hi

def doubleMap : CurveMorphism projLinePic projLinePic where
  degMap := 2
  degMap_pos := by decide
  pull := fun (n : ℤ) => 2 * n
  pull_zero := rfl
  pull_add := by
    change ∀ a b : ℤ, 2 * (a + b) = 2 * a + 2 * b
    omega
  pull_neg := by
    change ∀ a : ℤ, 2 * (-a) = -(2 * a)
    omega
  deg_pull := by intro a; rfl
  hasSec_pull := by
    change ∀ a : ℤ, 0 ≤ a → 0 ≤ 2 * a
    omega

def original : Rank2Bundle projLinePic := ⟨projLineO 1, fun (n : ℤ) => 0 ≤ n⟩
def pulled : Rank2Bundle projLinePic := ⟨projLineO 2, fun (n : ℤ) => -1 ≤ n⟩

lemma part4 : Part4 := by
  constructor
  · intro e d k D₁ D₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [numInter, numPull] <;> ring
  · refine ⟨projLinePic, projLinePic, doubleMap, original, pulled, projLineO (-1),
      rfl, ⟨by change (0 : ℤ) ≤ 0; decide, ?_⟩, rfl, ⟨rfl, ?_⟩, ?_,
      ⟨by change (-1 : ℤ) ≤ -1 + 0; decide, ?_⟩, rfl,
      by change (2 : ℤ) * (-1) < 0; decide⟩
    · change ∀ L : ℤ, L < 0 → ¬ 0 ≤ L
      omega
    · change ∀ L : ℤ, 0 ≤ L → -1 ≤ 2 * L
      omega
    · intro h
      exact h.2 (projLineO (-1)) (by change (-1 : ℤ) < 0; decide)
        (by change (-1 : ℤ) ≤ -1; decide)
    · change ∀ L : ℤ, L < 0 → ¬ -1 ≤ -1 + L
      omega

end OMA.P_mo_491587

theorem OMA.solution : type_of% @OMA.S_mo_491587.main := by
  exact ⟨OMA.P_mo_491587.part1, OMA.P_mo_491587.part2, OMA.P_mo_491587.part3,
    OMA.P_mo_491587.part4⟩
