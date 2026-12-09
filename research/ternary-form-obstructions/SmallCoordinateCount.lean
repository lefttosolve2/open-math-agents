import Mathlib

namespace TernaryObstructions.CoordinateCount
open Finset

private theorem odd_square_mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  have small : ∀ j : Fin 4, j.val^2 % 4 = j.val % 2 := by decide
  have eq := small ⟨a%4, Nat.mod_lt _ (by decide)⟩
  rwa [← Nat.pow_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at eq

private theorem all_odd {n x y z : ℕ} (mod8 : n%8=7) (rep : n=x^2+y^2+125*z^2) :
    Odd x ∧ Odd y ∧ Odd z := by
  have h : x%2 + y%2 + z%2 ≡ n [MOD 4] := by
    have a : x^2 ≡ x%2 [MOD 4] := (odd_square_mod_four x).trans
      (Nat.mod_eq_of_lt (by omega : x%2<4)).symm
    have b : y^2 ≡ y%2 [MOD 4] := (odd_square_mod_four y).trans
      (Nat.mod_eq_of_lt (by omega : y%2<4)).symm
    have c : z^2 ≡ z%2 [MOD 4] := (odd_square_mod_four z).trans
      (Nat.mod_eq_of_lt (by omega : z%2<4)).symm
    rw [rep]
    simpa using ((a.add b).add ((by decide : 125 ≡ 1 [MOD 4]).mul c)).symm
  change (x%2 + y%2 + z%2)%4=n%4 at h
  simp only [Nat.odd_iff]
  omega

/-- Halving a sum of two odd squares produces an odd sum of two squares. -/
private theorem halve {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    ∃ m : ℕ, Odd m ∧ (∃ a b : ℕ, m=a^2+b^2) ∧ x^2+y^2=2*m := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  let m := 2*(a^2+a+b^2+b)+1
  refine ⟨m,⟨_,rfl⟩,?_,by dsimp [m]; ring⟩
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨2*a+d+1,d,by dsimp [m]; ring⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨2*b+d+1,d,by dsimp [m]; ring⟩

private theorem double_two_squares (m : ℕ) :
    (∃ x y : ℕ, 2*m=x^2+y^2) ↔ ∃ x y : ℕ, m=x^2+y^2 := by
  have forward {k : ℕ} (hk : ∃ x y : ℕ, k=x^2+y^2) : ∃ x y : ℕ, 2*k=x^2+y^2 := by
    obtain ⟨x,y,eq⟩ := hk
    exact Nat.sq_add_sq_mul (by decide : 2=1^2+1^2) eq
  refine ⟨?_,forward⟩
  rintro ⟨x,y,eq⟩
  have xx := odd_square_mod_four x
  have yy := odd_square_mod_four y
  by_cases hx : Odd x
  · have hy : Odd y := by rw [Nat.odd_iff] at hx ⊢; omega
    obtain ⟨k,_,sk,doubled⟩ := halve hx hy
    rwa [show m=k by omega]
  · have hy : ¬Odd y := by rw [Nat.odd_iff] at hx ⊢; omega
    obtain ⟨a,rfl⟩ := Nat.not_odd_iff_even.mp hx
    obtain ⟨b,rfl⟩ := Nat.not_odd_iff_even.mp hy
    have reduce : m=2*(a^2+b^2) := by nlinarith
    exact reduce ▸ forward ⟨a,b,rfl⟩

noncomputable def twoSquares (Y : ℕ) : Finset ℕ := by
  classical exact (range (Y+1)).filter fun m => ∃ a b : ℕ, m=a^2+b^2

noncomputable def oddTwoSquares (Y : ℕ) : Finset ℕ := by
  classical exact (range (Y+1)).filter fun m => Odd m ∧ ∃ a b : ℕ, m=a^2+b^2

/-- Removing twice every sum of squares through Y/2 leaves exactly the
odd sums of squares through Y. Both sides include the input zero consistently. -/
theorem odd_two_square_count (Y : ℕ) :
    (oddTwoSquares Y).card + (twoSquares (Y/2)).card = (twoSquares Y).card := by
  classical
  let F := twoSquares Y
  have odds : F.filter Odd = oddTwoSquares Y := by
    ext m
    simp [F,twoSquares,oddTwoSquares,and_left_comm,and_comm]
  have evens : F.filter (fun m => ¬Odd m) =
      (twoSquares (Y/2)).image (fun m : ℕ => 2*m) := by
    ext n
    constructor
    · rintro h
      obtain ⟨hn,par⟩ := mem_filter.mp h
      obtain ⟨within,rep⟩ := mem_filter.mp hn
      have le := mem_range.mp within
      have hpar : n%2=0 := by rw [Nat.odd_iff] at par; omega
      have eq : 2*(n/2)=n := by omega
      exact mem_image.mpr ⟨n/2,mem_filter.mpr ⟨mem_range.mpr (by omega),
        (double_two_squares _).mp (eq.symm ▸ rep)⟩,eq⟩
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨within,rep⟩ := mem_filter.mp hm
      have le := mem_range.mp within
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
        (double_two_squares _).mpr rep⟩,by simp⟩
  have part := card_filter_add_card_filter_not (s:=F) Odd
  rw [odds,evens,card_image_of_injective _ (by intro a b h; change 2*a=2*b at h; omega)] at part
  exact part

noncomputable def smallCoordinates (X B : ℕ) : Finset ℕ := by
  classical exact (range (X+1)).filter fun n =>
    n%8=7 ∧ ∃ x y z : ℕ, z≤B ∧ n=x^2+y^2+125*z^2

/-- The count of represented inputs in the 7 mod 8 class with a short third
coordinate is bounded by the number of odd choices times the exact count of
odd sums of two squares through X/2. -/
theorem small_coordinate_count (X B : ℕ) :
    (smallCoordinates X B).card ≤ ((B+1)/2)*(oddTwoSquares (X/2)).card := by
  classical
  let pairs := (range ((B+1)/2)) ×ˢ (oddTwoSquares (X/2))
  let value := fun t : ℕ × ℕ => 2*t.2 + 125*(2*t.1+1)^2
  have sub : smallCoordinates X B ⊆ pairs.image value := by
    intro n hn
    obtain ⟨limit,mod8,x,y,z,zb,rep⟩ := mem_filter.mp hn
    have nle : n≤X := by have := mem_range.mp limit; omega
    obtain ⟨hx,hy,j,rfl⟩ := all_odd mod8 rep
    obtain ⟨m,odd,squares,eq⟩ := halve hx hy
    have mle : m≤X/2 := by omega
    refine mem_image.mpr ⟨(j,m),mem_product.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),odd,squares⟩
    · dsimp [value]; omega
  calc
    _ ≤ (pairs.image value).card := card_le_card sub
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs]

private def exampleWitnesses : List ℕ := [3,283,47,3,11,3,7,7,3,3,107,31,3,7,3,3,167,3,3,31,7,3,43,3]

private theorem example_obstructions : ∀ i : Fin 24,
    let p := exampleWitnesses[i.val]!
    let r := 1125767 - 125*(2*i.val+1)^2
    p ∈ r.primeFactors ∧ p % 4=3 ∧ Odd (padicValNat p r) := by decide +kernel

/-- A prime whose first successful third coordinate is 49. -/
theorem prime_minimum_49 :
    Nat.Prime 1125767 ∧
      1125767=429^2+801^2+125*49^2 ∧
      ∀ x y z : ℕ, 1125767=x^2+y^2+125*z^2 → 49≤z := by
  refine ⟨by norm_num1,by decide,?_⟩
  intro x y z rep
  by_contra! lt
  have h := (all_odd (by decide : 1125767%8=7) rep).2.2
  obtain ⟨i,rfl⟩ := h
  have hi : i<24 := by omega
  have info := example_obstructions ⟨i,hi⟩
  have rr : 1125767-125*(2*i+1)^2 = x^2+y^2 := by omega
  exact (Nat.not_even_iff_odd.mpr info.2.2)
    (Nat.eq_sq_add_sq_iff.mp ⟨x,y,rr⟩ _ info.1 info.2.1)

end TernaryObstructions.CoordinateCount
