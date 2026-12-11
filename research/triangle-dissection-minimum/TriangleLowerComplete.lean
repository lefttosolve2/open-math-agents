import AxisAssembly
import CertRowInterpret
import RowEnumeration
import ElevenComplete

open OMA.S_oeis_a290653
namespace TriLower

theorem fifteen_le_of_checked_rows
    (checked : ∀ n, n=12 ∨ n=13 ∨ n=14 → ∀ r, 2≤r → 2*r+2≤n → ∀ inside,
      AdmittedRows n r inside →
      ∃ q,axisCertOK n r (inferredSource r inside :: (inside++[[]])) q=true)
    {n : ℕ} (two : 2≤n) (d : HasPerfectDissection n) : 15≤n := by
  have twelve := twelve_le_of_dissection two d
  by_contra! small
  have cases : n=12 ∨ n=13 ∨ n=14 := by omega
  obtain ⟨P⟩ := compatible_rows_of_perfect two d
  apply no_compatible_catalog cases P
  intro i
  let R := P.row i
  obtain ⟨inside,hRows,admitted⟩ := R.admits_rows P.positive
  obtain ⟨q,hq⟩ := checked n cases R.r (R.two_interior P.positive) (R.bounds_card P.positive) inside admitted
  exact R.catalog_of_cert P.positive P.w.strictMono P.posCount P.negCount q (hRows ▸ hq)

end TriLower
