import OMAReductions.R_erdos_475_R1_H1_R1

namespace OMA.R_erdos_475_R1_H1_R1_H1_R1
open MvPolynomial
open scoped BigOperators

/-!
The exact integer coefficient is split into four size ranges so that each
certificate can be checked separately. No coefficient is omitted.
-/

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 7 →
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum))))).coeff (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 1 then 0 else (m+1)-1) (by simp)) = (([1,-1,-1,-4,-28,966,366468,359616276,595372941856,-18128730243333160] : List ℤ)[(m+1)-3]!)

def H2 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 9 →
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum))))).coeff (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 1 then 0 else (m+1)-1) (by simp)) = (([1,-1,-1,-4,-28,966,366468,359616276,595372941856,-18128730243333160] : List ℤ)[(m+1)-3]!)

def H3 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m ≤ 10 →
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum))))).coeff (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 1 then 0 else (m+1)-1) (by simp)) = (([1,-1,-1,-4,-28,966,366468,359616276,595372941856,-18128730243333160] : List ℤ)[(m+1)-3]!)

def H4 : Prop :=
  ∀ m : ℕ, 11 ≤ m → m ≤ 11 →
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum))))).coeff (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 1 then 0 else (m+1)-1) (by simp)) = (([1,-1,-1,-4,-28,966,366468,359616276,595372941856,-18128730243333160] : List ℤ)[(m+1)-3]!)

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_475_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 m hlo hhi
  by_cases h7 : m ≤ 7
  · exact h1 m hlo h7
  by_cases h9 : m ≤ 9
  · exact h2 m (by omega) h9
  by_cases h10 : m = 10
  · exact h3 m (by omega) (by omega)
  · exact h4 m (by omega) hhi

end OMA.R_erdos_475_R1_H1_R1_H1_R1
