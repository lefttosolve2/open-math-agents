import SixRankExclude
import CertRowInterpret
import RowEnumeration
namespace TriLower

theorem no_compatible_rows_of_checked_five
    (checked : ∀ n, n=12 ∨ n=13 ∨ n=14 → ∀ r, 2≤r → 2*r+2≤n → r≤5 → ∀ inside,
      AdmittedRows n r inside →
      ∃ q,axisCertOK n r (inferredSource r inside :: (inside++[[]])) q=true)
    {n : ℕ} (cases : n=12 ∨ n=13 ∨ n=14) (P : CompatibleRows n) : False := by
  have rows (i) (low : (P.row i).r≤5) :
      ∃ (d : ℕ) (W A : Fin n→ℤ),0<d ∧
        AxisRow.mk d (List.ofFn W) (List.ofFn A)∈axisCatalog n ∧
        (∀ v,(d:ℤ)*P.w v=(P.D:ℤ)*W v) ∧
        (∀ v,(d:ℤ)*(P.row i).height ((P.row i).tail v)=(P.D:ℤ)*A v) := by
    let R := P.row i
    obtain ⟨inside,hRows,admitted⟩ := R.admits_rows P.positive
    obtain ⟨q,hq⟩ := checked n cases R.r (R.two_interior P.positive) (R.bounds_card P.positive) low inside admitted
    exact R.catalog_of_cert P.positive P.w.strictMono P.posCount P.negCount q (hRows ▸ hq)
  by_cases fourteen : n=14
  · subst n; exact no_fourteen_from_smaller_ranks P rows
  · exact no_compatible_catalog cases P (fun i=>rows i (by have := (P.row i).bounds_card P.positive; omega))

end TriLower
