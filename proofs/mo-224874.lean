import OMAStatements.S_mo_224874
open OMA.S_mo_224874
namespace OMAAux_S_mo_224874

theorem main_aux : ∀ m n : ℕ, Nat.gcd m n = Nat.gcd (n % m) m  := by
  intro m n
  exact Nat.gcd_rec m n
end OMAAux_S_mo_224874

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by exact @OMAAux_S_mo_224874.main_aux
