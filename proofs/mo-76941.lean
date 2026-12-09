import OMAStatements.S_mo_76941

open OMA.S_mo_76941


theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    by_contra hne
    have hmod : n % 2 = 1 := by omega
    have hlt : n - 1 < n := by omega
    have heq := h (n - 1) hlt
    apply heq
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, Nat.mod_self]
    omega
  · intro hne i hi
    by_cases hin : i + 1 < n
    · have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hin
      rw [hmod]
      omega
    · have hi_eq : i + 1 = n := by omega
      have hi_sub : i = n - 1 := by omega
      rw [hi_eq, Nat.mod_self]
      omega
