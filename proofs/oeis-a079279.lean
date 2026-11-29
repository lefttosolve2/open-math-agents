import OMAStatements.S_oeis_a079279
import Mathlib

open OMA.S_oeis_a079279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079279.main) := by
  intro h
  have hs : ∀ j x y z, a (j + 1) = x → a (j + 2) = y → a (j + 3) = z → a (j + 4) = next x y z := by
    intro j x y z hx hy hz
    subst hx hy hz
    rfl
  have hn : ∀ x y z g : ℕ, (shared (z + g + 1) x y z = 1 ∨ shared (z + g + 1) x y z = 2) →
      (∀ d, d < g → ¬ (shared (z + 1 + d) x y z = 1 ∨ shared (z + 1 + d) x y z = 2)) →
      next x y z = z + g + 1 := by
    intro x y z g h2 h3
    unfold next
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, h2⟩
    · have hne : {m : ℕ | z < m ∧ (shared m x y z = 1 ∨ shared m x y z = 2)}.Nonempty := ⟨z + g + 1, by omega, h2⟩
      apply le_csInf hne
      rintro m ⟨hm, hg⟩
      by_contra hlt
      have e : z + 1 + (m - z - 1) = m := by omega
      exact h3 (m - z - 1) (by omega) (by rw [e]; exact hg)
  have st (g : ℕ) {j x y z : ℕ} (hx : a (j + 1) = x) (hy : a (j + 2) = y) (hz : a (j + 3) = z)
      (hsc : shared (z + g + 1) x y z = 1 ∨ shared (z + g + 1) x y z = 2)
      (hgap : ∀ d, d < g → ¬ (shared (z + 1 + d) x y z = 1 ∨ shared (z + 1 + d) x y z = 2)) :
      a (j + 4) = z + g + 1 :=
    (hs j x y z hx hy hz).trans (hn x y z g hsc hgap)
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 2 := rfl
  have h3 : a 3 = 3 := rfl
  have h4 : a 4 = 4 := st 0 h1 h2 h3 (by decide) (by decide)
  have h5 : a 5 = 8 := st 3 h2 h3 h4 (by decide) (by decide)
  have h6 : a 6 = 9 := st 0 h3 h4 h5 (by decide) (by decide)
  have h7 : a 7 = 10 := st 0 h4 h5 h6 (by decide) (by decide)
  have h8 : a 8 = 14 := st 3 h5 h6 h7 (by decide) (by decide)
  have h9 : a 9 = 15 := st 0 h6 h7 h8 (by decide) (by decide)
  have h10 : a 10 = 16 := st 0 h7 h8 h9 (by decide) (by decide)
  have h11 : a 11 = 21 := st 4 h8 h9 h10 (by decide) (by decide)
  have h12 : a 12 = 22 := st 0 h9 h10 h11 (by decide) (by decide)
  have h13 : a 13 = 26 := st 3 h10 h11 h12 (by decide) (by decide)
  have h14 : a 14 = 27 := st 0 h11 h12 h13 (by decide) (by decide)
  have h15 : a 15 = 28 := st 0 h12 h13 h14 (by decide) (by decide)
  have h16 : a 16 = 32 := st 3 h13 h14 h15 (by decide) (by decide)
  have h17 : a 17 = 33 := st 0 h14 h15 h16 (by decide) (by decide)
  have h18 : a 18 = 34 := st 0 h15 h16 h17 (by decide) (by decide)
  have h19 : a 19 = 38 := st 3 h16 h17 h18 (by decide) (by decide)
  have h20 : a 20 = 39 := st 0 h17 h18 h19 (by decide) (by decide)
  have h21 : a 21 = 40 := st 0 h18 h19 h20 (by decide) (by decide)
  have h22 : a 22 = 44 := st 3 h19 h20 h21 (by decide) (by decide)
  have h23 : a 23 = 45 := st 0 h20 h21 h22 (by decide) (by decide)
  have h24 : a 24 = 46 := st 0 h21 h22 h23 (by decide) (by decide)
  have h25 : a 25 = 51 := st 4 h22 h23 h24 (by decide) (by decide)
  have h26 : a 26 = 52 := st 0 h23 h24 h25 (by decide) (by decide)
  have h27 : a 27 = 56 := st 3 h24 h25 h26 (by decide) (by decide)
  have h28 : a 28 = 57 := st 0 h25 h26 h27 (by decide) (by decide)
  have h29 : a 29 = 58 := st 0 h26 h27 h28 (by decide) (by decide)
  have h30 : a 30 = 62 := st 3 h27 h28 h29 (by decide) (by decide)
  have h31 : a 31 = 63 := st 0 h28 h29 h30 (by decide) (by decide)
  have h32 : a 32 = 64 := st 0 h29 h30 h31 (by decide) (by decide)
  have h33 : a 33 = 68 := st 3 h30 h31 h32 (by decide) (by decide)
  have h34 : a 34 = 69 := st 0 h31 h32 h33 (by decide) (by decide)
  have h35 : a 35 = 70 := st 0 h32 h33 h34 (by decide) (by decide)
  have h36 : a 36 = 74 := st 3 h33 h34 h35 (by decide) (by decide)
  have h37 : a 37 = 75 := st 0 h34 h35 h36 (by decide) (by decide)
  have h38 : a 38 = 76 := st 0 h35 h36 h37 (by decide) (by decide)
  have h39 : a 39 = 81 := st 4 h36 h37 h38 (by decide) (by decide)
  have h40 : a 40 = 82 := st 0 h37 h38 h39 (by decide) (by decide)
  have h41 : a 41 = 86 := st 3 h38 h39 h40 (by decide) (by decide)
  have h42 : a 42 = 87 := st 0 h39 h40 h41 (by decide) (by decide)
  have h43 : a 43 = 88 := st 0 h40 h41 h42 (by decide) (by decide)
  have h44 : a 44 = 92 := st 3 h41 h42 h43 (by decide) (by decide)
  have h45 : a 45 = 93 := st 0 h42 h43 h44 (by decide) (by decide)
  have h46 : a 46 = 94 := st 0 h43 h44 h45 (by decide) (by decide)
  have h47 : a 47 = 98 := st 3 h44 h45 h46 (by decide) (by decide)
  have h48 : a 48 = 99 := st 0 h45 h46 h47 (by decide) (by decide)
  have h49 : a 49 = 100 := st 0 h46 h47 h48 (by decide) (by decide)
  have h50 : a 50 = 104 := st 3 h47 h48 h49 (by decide) (by decide)
  have h51 : a 51 = 105 := st 0 h48 h49 h50 (by decide) (by decide)
  have h52 : a 52 = 106 := st 0 h49 h50 h51 (by decide) (by decide)
  have h53 : a 53 = 111 := st 4 h50 h51 h52 (by decide) (by decide)
  have h54 : a 54 = 112 := st 0 h51 h52 h53 (by decide) (by decide)
  have h55 : a 55 = 116 := st 3 h52 h53 h54 (by decide) (by decide)
  have h56 : a 56 = 117 := st 0 h53 h54 h55 (by decide) (by decide)
  have h57 : a 57 = 118 := st 0 h54 h55 h56 (by decide) (by decide)
  have h58 : a 58 = 122 := st 3 h55 h56 h57 (by decide) (by decide)
  have h59 : a 59 = 123 := st 0 h56 h57 h58 (by decide) (by decide)
  have h60 : a 60 = 124 := st 0 h57 h58 h59 (by decide) (by decide)
  have h61 : a 61 = 128 := st 3 h58 h59 h60 (by decide) (by decide)
  have h62 : a 62 = 129 := st 0 h59 h60 h61 (by decide) (by decide)
  have h63 : a 63 = 130 := st 0 h60 h61 h62 (by decide) (by decide)
  have h64 : a 64 = 134 := st 3 h61 h62 h63 (by decide) (by decide)
  have h65 : a 65 = 135 := st 0 h62 h63 h64 (by decide) (by decide)
  have h66 : a 66 = 136 := st 0 h63 h64 h65 (by decide) (by decide)
  have h67 : a 67 = 141 := st 4 h64 h65 h66 (by decide) (by decide)
  have h68 : a 68 = 142 := st 0 h65 h66 h67 (by decide) (by decide)
  have h69 : a 69 = 146 := st 3 h66 h67 h68 (by decide) (by decide)
  have h70 : a 70 = 147 := st 0 h67 h68 h69 (by decide) (by decide)
  have h71 : a 71 = 148 := st 0 h68 h69 h70 (by decide) (by decide)
  have h72 : a 72 = 152 := st 3 h69 h70 h71 (by decide) (by decide)
  have h73 : a 73 = 153 := st 0 h70 h71 h72 (by decide) (by decide)
  have h74 : a 74 = 154 := st 0 h71 h72 h73 (by decide) (by decide)
  have h75 : a 75 = 158 := st 3 h72 h73 h74 (by decide) (by decide)
  have h76 : a 76 = 159 := st 0 h73 h74 h75 (by decide) (by decide)
  have h77 : a 77 = 160 := st 0 h74 h75 h76 (by decide) (by decide)
  have h78 : a 78 = 164 := st 3 h75 h76 h77 (by decide) (by decide)
  have h79 : a 79 = 165 := st 0 h76 h77 h78 (by decide) (by decide)
  have h80 : a 80 = 166 := st 0 h77 h78 h79 (by decide) (by decide)
  have h81 : a 81 = 171 := st 4 h78 h79 h80 (by decide) (by decide)
  have h82 : a 82 = 172 := st 0 h79 h80 h81 (by decide) (by decide)
  have h83 : a 83 = 176 := st 3 h80 h81 h82 (by decide) (by decide)
  have h84 : a 84 = 177 := st 0 h81 h82 h83 (by decide) (by decide)
  have h85 : a 85 = 178 := st 0 h82 h83 h84 (by decide) (by decide)
  have h86 : a 86 = 182 := st 3 h83 h84 h85 (by decide) (by decide)
  have h87 : a 87 = 183 := st 0 h84 h85 h86 (by decide) (by decide)
  have h88 : a 88 = 184 := st 0 h85 h86 h87 (by decide) (by decide)
  have h89 : a 89 = 188 := st 3 h86 h87 h88 (by decide) (by decide)
  have h90 : a 90 = 189 := st 0 h87 h88 h89 (by decide) (by decide)
  have h91 : a 91 = 190 := st 0 h88 h89 h90 (by decide) (by decide)
  have h92 : a 92 = 194 := st 3 h89 h90 h91 (by decide) (by decide)
  have h93 : a 93 = 195 := st 0 h90 h91 h92 (by decide) (by decide)
  have h94 : a 94 = 196 := st 0 h91 h92 h93 (by decide) (by decide)
  have h95 : a 95 = 201 := st 4 h92 h93 h94 (by decide) (by decide)
  have h96 : a 96 = 202 := st 0 h93 h94 h95 (by decide) (by decide)
  have h97 : a 97 = 203 := st 0 h94 h95 h96 (by decide) (by decide)
  have key := h 97 (by norm_num)
  rw [show 97 - 1 = 96 from rfl, show 97 - 14 = 83 from rfl, show 97 - 15 = 82 from rfl, h97, h96, h83, h82] at key
  norm_num at key
