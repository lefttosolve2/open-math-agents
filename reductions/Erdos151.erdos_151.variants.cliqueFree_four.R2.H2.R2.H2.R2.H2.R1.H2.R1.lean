import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H2.R1.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H2.R1.H2
-- Credit: @hkalodner

/-!
Elimination of all orders `n ≤ 60` and critical-core structural reduction at `n = 61`
for step `R2.H2.R2.H2.R2.H2.R1.H2` of Erdős Problem 151 (`K_4`-free).

1. Using the AlphaEvolve 60-vertex triangle-free graph with independence number 12
   (certifying `R(3,13) > 60`, hence `Erdos151.H n ≤ 12` for all `n ≤ 60`), we discharge
   all orders `n ≤ 60` unconditionally, reducing the target to the single order `n = 61`.
2. At `n = 61` with `Erdos151.H 61 = 13`, we discharge all triangle-2-edge-colorable
   graphs and extract a minimal non-triangle-2-edge-colorable critical core `C ≤ G`
   satisfying minimum active degree `≥ 8`, at least 10 core triangles per active vertex,
   at least 2 common core neighbors per core edge, and Seymour's global triangle-edge
   incidence rank bound.
3. For every active core vertex `a` of ambient degree 12 at `n = 61`, we prove the
   strengthened pivot-cost inequality with RHS `340 - 4 * 61 = 96`, forcing
   `C.degree a ≤ 10`, and split the remaining `n = 61` problem into non-full cores (`H1`)
   and cores containing a degree-12 vertex (`H2`).
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1_H2_R1

section Helpers

namespace R313

/-- Bit `60 * i + j` is the `(i, j)` entry of the adjacency matrix. -/
private def big : Nat := 0x8012004801294a3c00480120048014129002400900a4415801200480120c0a40090024009042020048012005c0529480000000a1328480120048012094a4000200012910a5200480120842a429002400900210024009002400f3284a4009002400094a5200480120004b529000400080a2429480120040001294a4009002404294a5200480000804a52900240010002529480120048420294a4009000400094a5200480120004a52900240091002529480120040801294a4009002040094a5200080130004a52900240009002529480120004101294a400120a040094a5200400012004a52900240401002529480080804801294a4001000240094a5200484080004a52900840009002529480120004801294a4009100240094a5200408012004a52900204009002529480130004801294a4000900240094a5200041012004a52900a04009002529400012004801294a4040100200094a5208048012004a5210002400900252948c000004001294a4000900240094a5200048012004a5299080000800252942a420001200094a8400900240094a1328000080004a520d00240090025208490120048012802450090024009008130048012004a0429002400900240

private def t (i j : Fin 60) : Bool := big.testBit (60 * i.val + j.val)

private theorem t_symm : ∀ i j : Fin 60, t i j = t j i := by decide +kernel

private theorem t_irrefl : ∀ i : Fin 60, t i i = false := by decide +kernel

private def G : SimpleGraph (Fin 60) where
  Adj i j := t i j = true
  symm := ⟨fun i j h => by simpa [t_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t_irrefl i] at h⟩

/-- Row `v` of the matrix, as a 60-bit mask of the neighbours of `v`. -/
private def R (v : ℕ) : ℕ := (big >>> (60 * v)) % 2 ^ 60

private theorem R_testBit (v : ℕ) (c : Fin 60) : (R v).testBit c.val = big.testBit (60 * v + c.val) := by
  rw [R, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [c.isLt, Nat.add_comm]

private theorem R_adj (a c : Fin 60) : (R a.val).testBit c.val = t a c := R_testBit _ _

private theorem tb_xor_pow {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (m ^^^ 2 ^ v).testBit x = true := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm hx), h]
  rfl

private theorem tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

private theorem card_le_erase_add_one {s : Finset (Fin 60)} {a : Fin 60} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private theorem erase_val (s : Finset (Fin 60)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 60
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

/-- An independent set meets the clique `{a, b}` at most once. -/
private theorem pair_erase (s : Finset (Fin 60)) (a b : ℕ) (hind : G.IsIndepSet (s : Set (Fin 60)))
    (hab : a = b ∨ (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    have hya : y.val ≠ a := fun h => hyx (Fin.ext (h.trans hxa.symm))
    refine ⟨hya, fun hyb => ?_⟩
    rcases hab with h | h
    · exact hya (hyb.trans h.symm)
    · have hadj : G.Adj x y := by
        show t x y = true
        rw [← R_adj, hxa, hyb]
        exact h
      exact hind hx hys (G.ne_of_adj hadj) hadj
  · push_neg at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

/-- `P m k`: every independent set inside the mask `m` has fewer than `k` vertices. -/
private def P (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 60), (∀ x ∈ s, m.testBit x.val = true) →
    G.IsIndepSet (s : Set (Fin 60)) → s.card < k

/-- The mask `m` without vertex `v` and its neighbours, for `v` in `m`. -/
private def clrv (m v : ℕ) : ℕ := (m ^^^ 2 ^ v) ^^^ ((m ^^^ 2 ^ v) &&& R v)

/-- Branch on vertex `v`: either it is in the set or it is not. -/
private theorem P_step' (m v k : ℕ) (h1 : P (clrv m v) k) (h2 : P (m ^^^ 2 ^ v) (k + 1)) :
    P m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := Finset.mem_erase.mp hx
      have hne : x.val ≠ v := fun h => hxa (Fin.ext (h.trans hav.symm))
      refine tb_clear (tb_xor_pow (hs x hxs) hne) ?_
      rw [← hav, R_adj]
      have : ¬ G.Adj a x := hind ha hxs (fun h => hxa h.symm)
      simpa [G] using this
    have := h1 _ hsub (hind.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have := Finset.card_erase_add_one ha
    omega
  · push_neg at hvs
    have := h2 s (fun x hx => tb_xor_pow (hs x hx) (hvs x hx)) hind
    omega

private theorem P_step (m v k m1 m2 : ℕ) (e1 : clrv m v = m1) (e2 : m ^^^ 2 ^ v = m2)
    (h1 : P m1 k) (h2 : P m2 (k + 1)) : P m (k + 1) := by
  subst e1 e2
  exact P_step' m v k h1 h2

/-- A search tree: a node branches on a vertex; a leaf covers the mask by `f` cliques.
Clique `i` of a leaf is the pair `(c / 4096 ^ i % 64, c / 4096 ^ i / 64 % 64)`. -/
private inductive Cert where
  | l : ℕ → ℕ → Cert
  | n : ℕ → Cert → Cert → Cert

/-- `cov f c m = true`: the `f` edges and single vertices packed in `c` cover the mask `m`. -/
private def cov : ℕ → ℕ → ℕ → Bool
  | 0, _, m => Nat.beq m 0
  | f + 1, c, m => (Nat.beq (c % 64) (c / 64 % 64) || (R (c % 64)).testBit (c / 64 % 64)) &&
      cov f (c / 4096) (m ^^^ (m &&& (2 ^ (c % 64) ||| 2 ^ (c / 64 % 64))))

private theorem cov_P : ∀ (f c m : ℕ), cov f c m = true → P m (f + 1) := by
  intro f
  induction f with
  | zero =>
    intro c m h s hs _
    have h0 : m = 0 := by simpa [cov, Nat.beq_eq] using h
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := hs x hx
      simp [h0] at this
    simp [this]
  | succ f ih =>
    intro c m h s hs hind
    simp only [cov, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨hab, hl⟩ := h
    obtain ⟨s', hss, hc, hv⟩ := pair_erase s _ _ hind hab
    have hsub : ∀ x ∈ s',
        (m ^^^ (m &&& (2 ^ (c % 64) ||| 2 ^ (c / 64 % 64)))).testBit x.val = true := by
      intro x hx
      have h1 := hs x (hss hx)
      obtain ⟨ha, hb⟩ := hv x hx
      simp [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, h1, Ne.symm ha, Ne.symm hb]
    have := ih _ _ hl s' hsub (hind.mono (Finset.coe_subset.mpr hss))
    omega

/-- `chk c m k = true` certifies `P m k`. -/
private def chk : Cert → ℕ → ℕ → Bool
  | .l f c, m, k => Nat.blt f k && cov f c m
  | .n v c d, m, k => Nat.blt 0 k && chk c (clrv m v) (k - 1) && chk d (m ^^^ 2 ^ v) k

private theorem chk_P : ∀ (c : Cert) (m k : ℕ), chk c m k = true → P m k := by
  intro c
  induction c with
  | l f c =>
    intro m k h
    simp only [chk, Bool.and_eq_true, Nat.blt_eq] at h
    intro s hs hind
    have := cov_P f c m h.2 s hs hind
    omega
  | n v c d ihc ihd =>
    intro m k h
    simp only [chk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hk, h1⟩, h2⟩ := h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact P_step' m v k (by simpa using ihc _ _ h1) (ihd _ _ h2)

open Cert

private def d3 : Cert :=
  n 36 (n 25 (n 49 (l 7 0xbee9e15c3c1c50b204b2c) (n 44 (l 7 0xbee9e150b2045c371cc01) (n 46 (l 7 0xe619f550b20471c0c3c01) (n 48 (l 7 0xe79bf59e150b204cb25d7) (n 33 (l 7 0xd6f50b2045c3cb271c041) (l 8 0xe6fd6750b2045c3cb271c041)))))) (n 57 (n 48 (l 6 0xcf2d67b9788b515204) (n 8 (l 6 0xcaed6789c2d45c3541) (n 3 (l 7 0xcaed6789c2d45417df104) (l 8 0xcf2d6789cb972d45417df104)))) (n 48 (n 50 (l 7 0xeba9e188bd6f5152045d7) (l 8 0xcefea78622d456cd71b97204)) (n 50 (n 11 (l 7 0xd6f9e17df2045c354171c) (n 39 (l 7 0x89c7df2045c3514541bef) (l 8 0xd6fe9c8a17df2045c3514541))) (n 53 (l 8 0xcc35eee9c8a12d47df204541) (n 8 (l 8 0xeba9e189cbee2d4c4156c5c3) (n 11 (n 1 (n 3 (l 6 0xbee9e1b2c7df71c104) (l 7 0xcef9e1b97b2c7df71c104)) (n 3 (l 7 0xbee9e1b15c717df71c104) (l 8 0xcef9e1b97b15c717df71c104))) (n 21 (n 3 (l 7 0xeba9e189cbeec717df104) (l 8 0xeba9e189ccefb97c717df104)) (n 3 (n 28 (l 7 0xbee9e1c41b2c7df514104) (l 8 0xbeeea7862c41b2c7df514104)) (n 28 (l 8 0xcef9e1b97c41b2c7df514104) (l 9 0xcefea7862b97c41b2c7df514104))))))))))) (n 50 (n 31 (n 58 (l 7 0xd6f8a15c3514541b6d104) (n 33 (l 7 0xd6f50b5c3541b6d71c104) (l 8 0xe6fb67d6a89c2d45c3541104))) (n 33 (l 8 0xd6f65550be9cc2d0630d7204) (n 58 (l 8 0xd6f943b6dc018e25e0554204) (n 48 (l 8 0x65550b8a39f5bf9817204965) (n 34 (l 8 0xe6fb67d6a9435e0204514541) (n 21 (n 39 (l 7 0x9657205c3e6f204aaa2cb) (n 3 (l 7 0xe6fd6a81c204b6d8e32cb) (l 8 0xe6fd6a95c817204b6d8e32cb))) (n 39 (n 3 (l 7 0xe6f81c50b204aaa659041) (l 8 0xe6f95c81750b204aaa659041)) (n 3 (l 8 0xe6fd6a81c50b2048c1b6d659) (l 9 0xe6fd6a95c81750b2048c1b6d659))))))))) (n 33 (n 25 (n 45 (l 7 0xd6f50b2045c38c179e71c) (n 1 (l 7 0xbeed6c50b2045c379e71c) (l 8 0xd71beeb235c3c1c50b20479e))) (n 48 (l 8 0xcefd71b2355eb97e8b510204) (n 8 (n 21 (n 46 (l 6 0xd7171ce8b8e34100c3) (l 7 0xd6fc6d71ce8b5c38e3410)) (n 44 (l 7 0xbee71ce8b5105c3c4179e) (n 46 (l 7 0xd7106371ce8b51079e0c3) (l 8 0xd6fc6d06371ce8b5105c379e)))) (n 21 (n 45 (l 7 0xd6f8dfe9c5c32c2410104) (n 47 (l 7 0x8dfe9c5c32c2c71410104) (l 8 0xd71cc35ee8dfe9c2c2410104))) (n 45 (l 8 0xd6f7dee9c5105c32c28c1104) (n 11 (n 35 (n 47 (l 6 0x5c3c7179e71c410104) (l 7 0xd71cc35ee79e71c410104)) (n 47 (l 7 0x7de5c3c41b2c71c410104) (l 8 0xcc35eed6c7dec4171c410104))) (n 35 (n 47 (l 7 0xe9c5105c3c7179e104082) (l 8 0xd71cc35eee9c51079e104082)) (n 47 (l 8 0x7dee9c5105c3c41b2c104082) (l 9 0xcc35eed6c7dee9c510c41104082))))))))) (n 48 (n 57 (l 8 0x65550b8a39f5ba55e0cc810d) (n 25 (l 8 0xd71ba5b235e09debcd50b108) (n 39 (n 46 (l 7 0xb2c5542e2cc810dc71820) (n 4 (l 7 0xcefb2c5542e2817c71965) (l 8 0xb2c5542e2817bcdcc8c71965))) (n 47 (n 11 (l 7 0xb2355e817204c71965410) (n 21 (l 7 0x8e2817204ebac71965410) (l 8 0xb2389e817510204ebac71965))) (n 11 (l 8 0xd71ba5b235e055ecc810d410) (n 21 (l 8 0xd71ba58e25e0cc810deba410) (l 9 0xd71ba5b235e089e510cc810deba))))))) (n 25 (n 46 (n 35 (l 7 0xd71e5e81ce0810d50b0c3) (n 49 (l 7 0x9de81ce0810d50bb2c0c3) (n 4 (n 30 (l 6 0xd6c81c50be380c3041) (l 7 0xe6cd6781c50be380c3041)) (n 30 (l 7 0xd6c81c50be0834d0c3041) (l 8 0xe6cd6781c50be0834d0c3041))))) (n 53 (n 3 (l 7 0xe5e81ce0810d50b8c1b6d) (l 8 0xe5e95c817e0810d50b8c1b6d)) (n 57 (n 3 (l 7 0xb6781ce0810d50b8c1aaa) (l 8 0xb6795c817e0810d50b8c1aaa)) (n 35 (n 3 (n 4 (l 6 0xe2fc6d81c50baaa79e) (l 7 0xc6d81cbcd50be08aaa79e)) (n 4 (l 7 0xe2fc6d95c81750baaa79e) (l 8 0xc6d95c817bcd50be08aaa79e))) (n 45 (n 3 (n 4 (l 6 0xe2f81c50baaa79e041) (l 7 0x81cbcd50be08aaa79e041)) (n 4 (l 7 0xe2f95c81750baaa79e041) (l 8 0x95c817bcd50be08aaa79e041))) (n 3 (n 4 (l 7 0xe2f9de81c50bc41b2caaa) (l 8 0x9de81cbcd50be08c41b2caaa)) (n 4 (l 8 0xe2f9de95c81750bc41b2caaa) (l 9 0x9de95c817bcd50be08c41b2caaa)))))))) (n 39 (n 47 (n 21 (l 7 0x95f81c5c388b204c71aaa) (n 28 (l 7 0x50b7df2045c3c41b2caaa) (n 31 (l 7 0x8a22d45c3c41b2caaa104) (l 8 0x9435e08a22d4204c41b2caaa)))) (n 8 (n 21 (l 7 0x9657205c3e71baa88b34d) (l 8 0xe6cbaa9435e07222d4c4134d)) (n 37 (l 8 0xe6cceac415542e2817344e38) (n 21 (n 23 (l 7 0xe71cea71c88b344e387df) (l 8 0xe71baa7df81c88b344cc3e38)) (n 23 (l 8 0xe6ccea89c2d4344c41e387df) (l 9 0xe6cbaa89c81f2d4344cc3c41e38)))))) (n 57 (n 8 (n 46 (l 7 0x8e22d4541720d7534d0c3) (n 28 (l 7 0xd6a8e305550b5c3b6d34d) (l 8 0x8e22d4541d6a9435e0b6d34d))) (n 37 (l 8 0x8e22d4541d6aced817344e38) (n 23 (l 8 0xd6aced8df05550b89c344e38) (n 34 (l 8 0xd6abad81f344cc3514541e38) (l 9 0xd6abad8df81c05550b344cc3e38))))) (n 8 (n 46 (n 21 (l 7 0xd71e8b8a372041034d0c3) (n 34 (l 7 0xd6c510c41eba82034d0c3) (n 1 (l 7 0xd6c81ce8b51079e34d0c3) (l 8 0xd71b2381ce8b51079e34d0c3)))) (n 21 (n 28 (l 7 0xc6dd6abcd5c38e34102cb) (l 8 0xc6dd6ae8b8a39435e0bcd410)) (n 28 (n 53 (l 7 0x41050b5c38c1b6d79e34d) (n 1 (l 7 0xb6cbcd41050b5c3aaa79e) (l 8 0xc6db23bcd41050b5c3aaa79e))) (n 53 (l 8 0x9435e0e8b89e5108c1b6d34d) (n 11 (n 1 (l 7 0xb6c9435e0bcdaaa79e410) (l 8 0xc6db239435e0bcdaaa79e410)) (l 9 0xc71b6c8c1eaa9435e089e510bcd)))))) (n 46 (n 11 (n 1 (l 7 0xd6c7de81c344cc3e38410) (n 31 (l 7 0xd71b15344cc3e3871c410) (l 8 0xd71b2355e81c344cc3e38410))) (n 21 (n 28 (l 7 0xd718df344cc3e38410082) (l 8 0xeb8d718e27e0344cc3410082)) (n 35 (l 8 0xeb8d71720510344cc379e082) (n 28 (l 8 0xd6c7de510344cc3c41e38082) (l 9 0xeb8d6c89e7e0510344cc3c41082))))) (n 11 (n 31 (n 47 (n 1 (l 6 0xb6c5c3aaa71c410104) (l 7 0xc6db155c3aaa71c410104)) (n 44 (l 7 0xcea0d7344c41e3871c410) (n 49 (l 7 0xcea0d7344e3871c555410) (l 8 0xd6aced0d7344541e3871c410)))) (n 44 (n 3 (l 7 0xe2f81c344c41aaa79e410) (l 8 0xe2fcea95c817344c4179e410)) (n 47 (n 1 (n 3 (l 6 0x81cb6daaa79e410104) (l 7 0x95c817b6daaa79e410104)) (n 3 (l 7 0xc6d81c795aaa8e3410104) (l 8 0xc6d95c817795aaa8e3410104))) (n 1 (n 3 (l 7 0xd6a81c344e38b6d79e410) (l 8 0xd6aced95c817344e3879e410)) (n 3 (l 8 0xc6dd6a81c795344e388e3410) (n 28 (n 42 (l 7 0xc6d795344e388e35d7410) (l 8 0xd71b73795344e388e35d7410)) (n 42 (l 8 0xc6d817795344e389658e3410) (l 9 0xd71b73817795344e389658e3410)))))))) (n 21 (n 28 (n 47 (l 7 0xc6d8df5c3aaa410104082) (n 51 (l 7 0xd718df344e385d7410082) (l 8 0xc6dd6a8df3445c3e38410082))) (n 47 (n 31 (l 7 0xc6deaa5c38a2410104082) (l 8 0xc6deaa8e29435e0410104082)) (n 3 (l 8 0xeb8ab5c6d8e27e0344410082) (n 31 (n 42 (l 7 0xc6d344e388a25d7410082) (l 8 0xeb8d71b733448a25d7410082)) (n 42 (l 8 0xc6d8e2817344e38965410082) (l 9 0xeb8d71b738e2817344965410082)))))) (n 28 (n 47 (n 35 (l 7 0xc6d5105c3aaa79e104082) (l 8 0xb6c7de5105c3c41aaa104082)) (n 35 (n 51 (l 7 0xd71510344e3879e5d7082) (l 8 0xc6dd6a5103445c3e3879e082)) (n 45 (l 8 0xd6a7de5103445c3e38082041) (l 9 0xcead6c7de0d7510344c41e38082)))) (n 31 (n 47 (l 8 0xb6ceaa5105c3c418a2104082) (n 42 (l 8 0xb6c5103445c3c41e388a2082) (l 9 0xeb8d6cb730d7510344c418a2082))) (n 47 (n 35 (l 8 0xc6deaa9435e051079e104082) (l 9 0xb6ceaa9435e089e510c41104082)) (n 3 (n 35 (l 8 0xeb8ab5c6d51034482079e082) (l 9 0xeb8ab5b2d89e510344c41820082)) (n 35 (n 42 (l 8 0xc6d817510344e3896579e082) (l 9 0xeb8d71b7381751034496579e082)) (n 42 (l 9 0xb6c89e817510344c41e38965082) (l 10 0xeb8d6cb7389e817510344c41965082)))))))))))))))))

private theorem c3 : P 517901586881653022 11 := chk_P d3 517901586881653022 11 (by decide +kernel)

private def d5 : Cert :=
  n 24 (n 8 (n 39 (l 7 0xe79c77d2eca955688bc03) (n 49 (l 7 0xd2ee8b8a6a69556c034d3) (l 8 0xdeed35ca9e8b8a6556e53c03))) (n 55 (n 48 (l 7 0xd74ca9e539e688b596249) (n 39 (l 7 0xe74ca97d68a22d124338e) (l 8 0xd74ca99a27d6e532d124338e))) (n 39 (n 48 (l 6 0xd33e71ca955688bb89) (n 50 (l 6 0xe7488b45559f24338e) (n 21 (l 7 0xcf3d2e243e7188b7df38e) (n 52 (l 7 0x7d68a22d1243c71a6938e) (l 8 0xe71cc326e7d68a22d1a6938e))))) (n 48 (l 8 0xd33d71ca9e8b8a6556e53b89) (n 50 (l 8 0xd749a688b45559fe53e8e243) (n 52 (l 8 0xa5544b8a659fe8e243c714d3) (l 9 0xd71cc326ea5544b8a659fe53e8e))))))) (n 21 (n 57 (n 8 (l 6 0xcaed759e65c3c1c88b) (n 3 (l 7 0xcaed6771c88b9847df38e) (l 8 0xcf2d677dfc1c39788bb89984))) (n 8 (n 39 (l 6 0xcb1d34baf5c3c1c88b) (l 8 0xd74c72b974dcc03be6e8b8a1)) (n 39 (n 46 (l 7 0xcc37df71cc0e88bc71104) (l 8 0xcb1cef7dfc1c39788b0c9d04)) (n 46 (l 8 0xd7186188be8ecc3c1f713984) (n 3 (n 34 (l 6 0xcb1d6fe8ed047df4d3) (n 53 (l 7 0x71338ee8b984cb28617df) (l 8 0xcb1d049af71338ee8b8617df))) (n 28 (n 47 (l 7 0xcb15ced048617df2cb249) (n 52 (l 7 0xcb15ce9a68617df2cb249) (l 8 0xd71cb35ce9848617df2cb249))) (n 14 (n 34 (l 7 0xd75c72cefd047df4d3249) (n 47 (l 7 0xcb1d048617df4d32cb249) (n 52 (l 7 0xcb19a68617df4d32cb249) (l 8 0xd71cb39848617df4d32cb249)))) (l 9 0xd74c72cef984e8b8a1c1f5d3249)))))))) (n 51 (n 19 (n 38 (n 48 (l 6 0xd71e8bb89a69861596) (l 7 0xd717d644be8eb89a69861)) (n 48 (l 7 0xc71d6ce8b8a1b89a44596) (l 8 0xd6c8a17d62d1e8eb89a44c41))) (n 38 (n 14 (l 7 0xd71e617df59c44bb89a69) (n 11 (l 7 0xd71e617dfc1c597b89a69) (n 22 (l 7 0xd71ebae61c11b89a69514) (l 8 0xd71e61e9cc1f457b89a69514)))) (n 48 (l 8 0xe71d6cea78625d62d4b89a44) (n 58 (l 8 0xd6c8a17d65d1b89a44c41514) (n 23 (n 33 (l 7 0xd6c50ba44c417df71c249) (l 8 0xe6cd6789c2d4a44c417df249)) (n 11 (n 49 (l 7 0x9e17df59cb89a44b2c38e) (n 22 (l 7 0xe79b359e1b89a4438e041) (n 33 (l 7 0xd6cb89a447df71c38e041) (l 8 0xe6cd67b89a447df71c38e041)))) (n 33 (l 8 0xd6c7df59c50eb89a44c41451) (l 9 0xe6cd6789c59f50eb89a44c41451)))))))) (n 57 (n 48 (l 8 0xdeeca92481269f58995d62d4) (n 8 (l 8 0xdeeca9d678997162d45c3981) (n 23 (l 8 0xdc4a72d677d989c2d4981249) (n 34 (n 46 (l 7 0xd677d650ea444510c3041) (l 8 0xdc4a72d677d650e243451041)) (n 4 (l 8 0xcaed677167d944b50e243041) (l 9 0xdeeca9d677167d944b50e243981)))))) (n 23 (n 38 (n 58 (l 7 0xd34d71ca9c1f209861514) (l 8 0xdf1d74ca9c1c7d950b209861)) (n 53 (l 8 0xdc4a72e9c8a165f2d4209c01) (n 58 (l 8 0xc41d04a6fcac8a1c1f209514) (n 4 (n 34 (l 7 0xcacc41c1fbef9e7514249) (l 8 0xcac9e1c41c1c7d950bbef249)) (n 34 (l 8 0xdf1074be9cacc1f2099e7514) (l 9 0xdf1074be9cac9e1c1c7d950b209)))))) (n 38 (n 48 (n 46 (n 11 (l 6 0xd71653a69861596208) (l 7 0xd71e994d4a69861596208)) (n 49 (n 11 (l 6 0x653248d34a69861596) (l 7 0xe994d4248d34a69861596)) (l 8 0x65350beb7d74ca9248861596))) (n 58 (l 8 0xd71d2eca97d6513211243861) (n 8 (n 19 (n 46 (l 6 0xd71a698615962cb0c3) (l 7 0xdf1d74ca98615962cb0c3)) (n 46 (l 7 0xd7171650ba698616590c3) (l 8 0xdf1d74ca971650b8616590c3))) (n 46 (n 19 (l 7 0xd717d644ba6986138e0c3) (l 8 0xd717167d944b50ea698610c3)) (n 19 (l 8 0xdf1d74ca97d644b24386138e) (l 9 0xdf1d74ca97167d944b50e243861)))))) (n 48 (n 46 (n 39 (l 7 0x8992d4a69108c71b2c596) (n 11 (l 7 0xc71d6c653a69108861596) (l 8 0xc71d6ce998a14d4a69108596))) (n 53 (l 8 0xeba65350bdc4a728a1209596) (n 4 (n 11 (l 7 0xc71cac9e14d9bef596249) (n 19 (l 7 0xc71cac8a1ebabef596249) (n 25 (l 7 0xc71cac9e1bef596514249) (l 8 0xc71cacea7862bef596514249)))) (n 58 (l 8 0xbe9c71cac8a1513248d34596) (n 19 (l 8 0xdf1be9cac86188b248d34596) (l 9 0xdf1be9cac9e18992d4248d34596)))))) (n 58 (n 8 (n 50 (l 6 0xd6f8a1513d015960c3) (l 8 0xc41d2ed6cbe98a15135960c3)) (n 46 (l 8 0xd6c8a17d6513a44c414510c3) (n 53 (l 8 0x8a17d6513cb2a44243451041) (l 9 0xc41d04a6fcac8a17d6513243451)))) (n 8 (n 53 (l 8 0xdeeca965350b8a17160c3041) (n 19 (n 46 (l 7 0x86188bc41b2ca695960c3) (l 8 0xdf1074be9cac86188b5960c3)) (n 34 (n 46 (l 7 0xc41b2ca699e75965140c3) (l 8 0xdf1074be9cac9e75965140c3)) (n 46 (l 8 0x9e171650bc41b2ca696590c3) (l 9 0xdf1074be9cac9e171650b6590c3))))) (n 46 (n 19 (l 8 0xd6c8a17d62d1a44c4138e0c3) (n 34 (l 8 0xb2cd677d650ea44c414510c3) (l 9 0xd6c9e17167d944b50ea44c410c3))) (n 53 (n 34 (l 8 0xdc4a727d64d350e243451041) (n 19 (l 8 0xdc4a727d644b24386138e041) (l 9 0xdc4a727167d944b50e243861041))) (n 19 (n 4 (l 8 0xcac8a17d62d1243c41bef38e) (l 9 0xdf1074be9cac8a17d62d124338e)) (n 34 (n 4 (l 8 0xcac7d650e243c41bef9e7451) (l 9 0xdf1074be9cac7d650e2439e7451)) (n 4 (l 9 0xcac9e17167d944b50e243c41bef) (l 10 0xdf1074be9cac9e17167d944b50e243))))))))))))))

private theorem c5 : P 486339035107314458 11 := chk_P d5 486339035107314458 11 (by decide +kernel)

private def d7 : Cert :=
  n 24 (n 31 (n 58 (l 6 0xd749a2551243b6d4d3) (n 39 (l 7 0xe74df75512e2243aaa38e) (n 42 (l 7 0xe74df75512e2243b6d38e) (l 8 0xd74dd544b8a6e53243b6d38e)))) (n 39 (l 8 0xc11388943260dd5a96d392e2) (n 42 (n 17 (l 6 0xe748378e2243b6d38e) (l 8 0x388943260d398e3dd588bb6d)) (n 17 (l 8 0xdf78e29a0d35b56e53e8e243) (n 14 (l 8 0xd74826b6d595de3e5388b243) (n 32 (l 8 0xc2d0e5e8b8a3595e53d75208) (l 9 0xc2d595de3e8b8a6943d74e53248))))))) (n 32 (n 48 (n 19 (l 6 0xd6fe8b8a3595204965) (l 8 0xeb9bf59e38992d4556204965)) (n 58 (l 8 0xd6fb565138a28c1551204943) (n 19 (l 8 0x8e22d1541d6f5ad38e204943) (n 21 (l 8 0xe6fd6ab6d9e388b38e204943) (n 8 (l 8 0xd759eda96bf98992d49438c1) (n 11 (n 39 (l 7 0xe6fa9638e943659104041) (l 8 0xe6fd6a5ad38e9438c1659104)) (n 35 (l 8 0xe6fd6a5ad50e451943659104) (n 37 (l 8 0xd759eda96bf9899514104041) (n 53 (l 8 0x899b5650ee794511040c3041) (l 9 0xe6fa96b6789950e4511040c3041)))))))))) (n 48 (n 39 (l 8 0x8992d4577134e6f597209965) (n 34 (l 8 0xeb9dd55974d4bf5d04209965) (n 57 (l 8 0x965984de355959750b209d75) (n 4 (l 8 0x6555974d4e8bd6f9618e3249) (l 9 0x6555974d4e8bd74be6de3961248))))) (n 58 (n 37 (l 8 0xd6fb6d5974d45418e2d04209) (n 1 (l 8 0xd6f8a1b6d59f5135d10c9204) (n 8 (l 8 0xd74be68e38a1b6d5955135c3) (n 22 (l 8 0xd34d6f9848e38a1513243451) (n 23 (l 8 0xd34d6f9848a18df554b6d249) (l 9 0xd34d6f9848a18df513551243b6d)))))) (n 19 (n 37 (l 7 0xde3541d04d6f5ad88b209) (n 8 (l 8 0xd74be6063dd55ad86188b0c3) (n 1 (l 8 0xd6f8a1b6d59f2d1dc424338e) (n 34 (l 8 0xdf7134d6fb6d59f55124338e) (n 4 (l 8 0xd6f8dfb6d59544b24386138e) (l 9 0xd748dfdd55adbe644b24386138e)))))) (n 37 (n 21 (l 8 0xe6fd6ab6d9e388bd042095d7) (n 35 (l 8 0xe6fd6ab6d59750bd04209659) (l 9 0xe6fb67d6a8995972d4dc4209d01))) (n 21 (n 34 (l 7 0xe6fb67d6a5ce0c9d0421f) (n 39 (l 8 0xe6f5ce0c9d0421faaa71c2cb) (n 8 (n 42 (l 7 0xd34e6f5c3b6d8e371c2cb) (l 8 0xd74be6e615c3b6d8e371c2cb)) (n 38 (l 8 0xd74e618df5ce0c9b6d71c2cb) (n 52 (l 8 0xaa18df5ce0c9befb6d71c2cb) (n 3 (n 33 (l 7 0xd6f8dfb6d71c38e2cb104) (l 8 0xe6fd6a8dfb6d71c38e2cb104)) (n 33 (l 8 0xd6f8df5ceb6d71c2cb249104) (l 9 0xe6fd6a8df5ceb6d71c2cb249104)))))))) (n 34 (n 8 (l 8 0xd759eda96bf95c3d01df7514) (l 9 0xe6fb67d6a59f50e5d10c9dc4d01)) (n 8 (n 39 (l 8 0xe6faaa59c50b5c3d01df7659) (n 22 (l 8 0xd34d6f9818f7e6150b6590c3) (n 1 (n 33 (l 7 0xd6f50b5c3df7b6d71c659) (l 8 0xe6fd6a50b5c3df7b6d71c659)) (n 42 (l 8 0xd34e6fde350b5c3b6d71c659) (l 9 0xd74be6de3e6150b5c3b6d71c659))))) (n 22 (n 38 (l 7 0xd74de3e6144b50e243659) (l 9 0xe74d6f9e11378c144b50e243659)) (n 38 (n 23 (l 8 0xd74de3e617d950bb6d71c249) (l 9 0xd74de3e617d944b50e243b6d71c)) (n 35 (n 23 (n 52 (l 7 0xaa150bbefb6d71c659249) (n 33 (l 7 0xd6f50bb6d71c659249104) (l 8 0xe6fd6a50bb6d71c659249104))) (n 52 (l 8 0xaa144b50e243befb6d71c659) (n 11 (n 33 (l 7 0xd6f243b6d71c65938e104) (l 8 0xe6fd6a243b6d71c65938e104)) (n 33 (l 8 0xd6f50e243b6d71c659451104) (l 9 0xe6fd6a50e243b6d71c659451104))))) (n 52 (n 23 (l 8 0xb6786a7d950bdf7bef71c249) (l 9 0xb6786a7d944b50e243df7bef71c)) (n 23 (n 33 (l 8 0xd6f7d950bdc4b6d71c249041) (l 9 0xe6fb67d6a7d950bdc471c249041)) (n 33 (l 9 0xd6f7d944b50edc4243b6d71c041) (l 10 0xe6fb67d6a7d944b50edc424371c041)))))))))))))))

private theorem c7 : P 482347983992146714 11 := chk_P d7 482347983992146714 11 (by decide +kernel)

private def d9 : Cert :=
  n 33 (n 8 (n 46 (l 7 0xd71713e8bc039a68e3410) (n 28 (l 7 0xd74c6dbe65c38e34102cb) (l 8 0xd74c6dbe6c035d3e8b8e3410))) (n 48 (n 46 (l 7 0xd71e8b984cf38e34d3410) (n 47 (l 7 0x5d3e8bd04c718e3410249) (l 8 0xd33d711265d3e8b8e3410249))) (n 46 (l 8 0xd718df713e8e984cc32c2410) (n 51 (n 58 (l 7 0xd718df5d3984410249082) (l 8 0xd718df7135ce9842c2410249)) (n 23 (n 53 (l 7 0x8dfe9c9842c2b6d410249) (l 8 0xd049afc6d8dfe9c2c2410249)) (n 53 (l 8 0x8df713e8e9842432c2b6d410) (l 9 0xd049afc6d8df713e8e2432c2410))))))) (n 39 (n 8 (l 8 0xd2eab081c9435d8e71bcd88b) (n 46 (l 8 0x7df81c60434ec380f3e7188b) (n 48 (l 8 0xd34cef817604349e7188b965) (n 32 (l 7 0xe2fe7160434e943cea88b) (n 47 (l 8 0x7df95c39788b0c9d04c71aaa) (l 9 0x5ce0c9344d38e71cea61c95f88b)))))) (n 47 (n 48 (n 32 (l 7 0xe8b8a3204c719654d3410) (l 8 0xe8b8a35d3d04209c71965410)) (n 8 (l 8 0x95c0d7834c6d4eae8b8a3410) (n 28 (l 8 0xc6d8df5ce0c9d042c2aaa410) (n 23 (l 8 0xc6deaa95f8e2d042c2410249) (n 11 (l 8 0xc6d8e37e0a9324394ed04410) (n 31 (l 8 0xc6da93e8ed042438a2410082) (l 9 0xc6d8e2e8e943260a93d04410082))))))) (n 48 (n 52 (l 8 0x9a5e8b8a36174cd248c71410) (n 4 (l 8 0xd71ba5e8b8a32605d3e50cf3) (n 9 (l 8 0xd719a5e8b8a36185d3e50cf3) (l 9 0xd71ba5e8b8a39a05d8e504cdcc8)))) (n 8 (n 28 (n 46 (l 7 0xd71e509a68e334d2cb0c3) (l 8 0xd74c6daa6e505c38e334d2cb)) (n 23 (l 8 0xc6dd34d6a9a5e8b8a3e5034d) (n 42 (l 8 0xc6dd20e508e388b94361834d) (n 57 (l 8 0xbad9a08e388b943d7561834d) (n 34 (l 8 0xd71b6ed204cd943eba618410) (n 37 (l 8 0xd75c6dd204cde8b8e3618410) (n 52 (l 8 0xc6d4cde8b9a68e36184100c3) (l 9 0xd71b6e9a04cde8b8e36184100c3)))))))) (n 52 (n 28 (l 8 0x5d738d243c6daa68df2c2410) (n 14 (l 8 0xc6d9a28dfa932432c2618410) (n 3 (l 8 0xc6deaa9a28df4cd2c2618410) (n 11 (l 7 0xc6d9a57e3a935d8349410) (n 19 (n 31 (l 7 0xc6d9a2eba618410249082) (l 8 0xc6d9a58a3eba618410249082)) (l 9 0x9659a28dfabac6d617349410082)))))) (n 19 (n 37 (l 8 0xd71b738e2809604eba2c2410) (n 9 (l 8 0xd71b739a28df118e8e2c2410) (n 11 (l 8 0xd71b6e9a07e3118cc341038e) (n 38 (l 8 0xd71b6e8dfe8ecc3618410082) (l 9 0xd71b6e8e27e0e8e604cc3410082))))) (n 37 (n 57 (l 8 0x617809344d6aced8e388be38) (n 11 (n 4 (n 32 (l 6 0xd75c6dceae388e3410) (n 42 (l 6 0xc6de388e35d7410249) (l 7 0xd71b73e388e35d7410249))) (n 9 (l 7 0xd75c6dcea617e388e3410) (n 23 (l 7 0xd75c6dceae388e341034d) (n 42 (l 7 0xc6de388e382061841034d) (l 8 0xd71b73e388e382061841034d))))) (n 42 (l 8 0x617809344c6d8e2e38410082) (l 9 0x617809344eb8d71b738e2410082)))) (n 58 (n 9 (l 8 0xd71b738a28df984617410082) (n 23 (l 7 0xd71b739a28df10d410082) (n 4 (l 7 0xd71b6e8e27e0cc3410082) (n 45 (n 31 (l 7 0x9a2d7561841034d0c3082) (l 8 0x8e29a0d7561841034d0c3082)) (n 31 (l 8 0xd719a2cc3bae61841034d082) (l 9 0xd718e29a0cc3bae61841034d082)))))) (n 23 (n 34 (n 49 (l 7 0xcea249344e387df410082) (l 8 0xd6aced249344410e42e387df)) (n 42 (l 8 0xc6d8dfe5008b249344e3871c) (l 9 0xd71b738dfe5008b984349e3871c))) (n 9 (n 34 (n 49 (l 7 0xcea604e387df41038e082) (l 8 0xd6aced604410e42e387df38e)) (n 42 (l 8 0xc6d8dfe5008b71c604e3838e) (l 9 0xd71b738df98461ce5008be3838e))) (n 34 (n 42 (l 8 0xc6d81f60434e410e42e380c3) (l 9 0xd71b6e81f60434ecc3410e42e38)) (n 42 (l 9 0xc6d8df81ce5060434e08be380c3) (n 4 (l 9 0xd71b6e8df81ce5008bcc3e3838e) (l 10 0xd71b6e9a07e3718e5038d08bcc3e38))))))))))))))

private theorem c9 : P 521261899481443100 11 := chk_P d9 521261899481443100 11 (by decide +kernel)

private def d11 : Cert :=
  n 42 (n 8 (n 35 (l 7 0xc6dd20e509436db34d2cb) (l 8 0xe74837c6d9d088b9436db34d)) (n 17 (n 32 (n 39 (l 6 0xe71e388a26db38e0c3) (l 7 0xc6d8e2e42e386db38e0c3)) (l 8 0xe34e429edc778e27db24338e)) (n 31 (l 8 0xe34410e429edc772e238d243) (n 39 (l 8 0x96538d243837c79d3888b6db) (n 57 (l 8 0x38d943260de388be38b6d6db) (n 9 (l 8 0xe34df7c6d8e294e2c26db410) (l 9 0xe34837c6d8e238d9432c26db410))))))) (n 39 (n 8 (l 8 0xe71deed20a650f058d88b6db) (n 37 (l 8 0xe79d33df1809356e3088b6db) (n 32 (l 8 0xe16c1134e0f3e712e2bae6db) (n 48 (l 8 0xe79d33df1b8935688ba696db) (n 13 (l 7 0xe71deed387db88bcc3a69) (n 52 (l 8 0xdf16db7d68a22d1243a6938e) (n 55 (l 8 0xe167db8a22d1243e79a6938e) (l 9 0xe71cc326ee167db8a22d1a6938e)))))))) (n 8 (n 45 (n 57 (l 7 0x9a0de388b943d756db34d) (n 32 (l 7 0xe8b8a34cd943d756db410) (l 8 0xd74de3e8b8a64cd9436db410))) (n 55 (n 37 (l 7 0xe794164cdd3588bc306db) (n 57 (l 7 0x58d9a688bc03d75a696db) (l 8 0xd744cd5909a688bc03a696db))) (n 57 (l 8 0xc0396e9a0a6358d88bd756db) (n 37 (l 8 0xd71e8b8a3d204cd590c306db) (n 32 (l 8 0xd71e8b8a34cd590c03bae6db) (l 9 0xd71d2ea63e8b8a64cd590c036db)))))) (n 37 (n 57 (l 8 0xe30b7358d260de388bd756db) (n 22 (n 55 (l 6 0xd7488bc306db4d3249) (l 8 0xd33d71e8b8a3809c306db4d3)) (n 55 (l 8 0xd74b6dc022e2e133496db410) (n 52 (l 8 0xe8b0b0b718a34d33496db410) (n 11 (l 8 0xd71e30b734cd2608e36db410) (l 9 0xeb8d71b738e24cd260c026db410)))))) (n 48 (n 55 (l 8 0xd74590e539a688b349a696db) (n 52 (l 8 0xa63e8b8a65904d3349c716db) (n 57 (l 8 0xb89826a6335688bd75cf36db) (n 9 (l 8 0xd71a63e8b8a6590cf36db4d3) (n 34 (l 8 0xd71a604cd590ebacf3bae6db) (l 9 0xd719a0a634cd590e8bcf3bae6db)))))) (n 22 (n 55 (l 8 0xd749a2e532d1243a696db38e) (n 52 (l 8 0xa638a62d1e8e243c716db4d3) (n 9 (l 8 0xd71a638a6e532d1e8ecf36db) (n 11 (l 8 0xd719a0a63e53cc3bae6db38e) (n 57 (n 32 (l 7 0x8e2cc3d75bae6db45138e) (l 8 0xa638a6cc3d75bae6db45138e)) (n 32 (l 8 0xd718e2e8ecc3bae6db4d3451) (l 9 0xd71a638a6e8ecc3bae6db4d3451))))))) (n 32 (n 57 (l 8 0xbad8e22d134ecc3e38d756db) (n 11 (l 8 0xd71b6ee1334ecc38e36db410) (n 13 (l 8 0xeb8d71b6e8e2cc36db410082) (l 9 0xd71b6e8e2e13450e8ecc36db082)))) (n 57 (n 35 (n 9 (l 7 0xced44be38d759a66db38e) (l 8 0xbad38d44bcc3e38d759a66db)) (n 9 (l 8 0xdf3b699a27db2d1e38d7538e) (l 9 0xdeeb699a27db2d134ecc3e38d75))) (n 55 (l 9 0xd74b699a27dbe1345034e2432c2) (n 11 (n 45 (l 8 0xd748e37dbe1334e2439a6410) (n 52 (l 8 0xa637db4d334e243c719a6410) (l 9 0xd71cc326ea637dbe1334e9a6410))) (n 13 (n 45 (l 8 0xeb8d359a68a37db4100c3082) (l 9 0xeb8d71d2ea638a67dbcc3410082)) (n 45 (l 9 0xd749a68a37dbe13450e8e243082) (n 52 (l 9 0xa638a67db450e8e243c714d3082) (l 10 0xd71cc326ea638a67dbe13450e8e082)))))))))))))

private theorem c11 : P 557152149290314508 11 := chk_P d11 557152149290314508 11 (by decide +kernel)

private def d13 : Cert :=
  n 48 (n 4 (l 8 0xcefc71e6cba56622605d62d4) (n 46 (l 8 0xc71e6ca608992d458dcc86db) (n 32 (l 8 0xc71e6cbdb8993562d4cc8965) (n 47 (l 8 0xdf18995d62d4248d34b2c965) (l 9 0xd33df1e6ca656622093565db2d4))))) (n 8 (n 46 (l 8 0xe6ca6071b8992d458dc410c3) (n 28 (l 8 0xdf1074e6caa9bcd50b5c3659) (n 23 (l 8 0xdf1074e6caaaa658992d4bcd) (n 41 (l 8 0xdf1074e6c8992d458d6db0c3) (n 57 (l 8 0xde08992d4aaa58d9436db041) (n 1 (l 8 0xde0aaa58dbdb8992d4943b2c) (l 9 0xd20df1aaa58dbdb8992d4943b2c))))))) (n 23 (n 47 (n 34 (n 1 (l 6 0x95fdc4b2caaa514249) (l 7 0xd04df195fb2caaa514249)) (n 1 (l 7 0x95c7d950bdc4b2caaa249) (l 8 0xd04df195c7d950bb2caaa249))) (n 52 (l 8 0x9657227d9df1a6a2d4349b2c) (n 4 (n 25 (l 7 0xe6c95c50bc41e38aaa249) (l 8 0xe6ccea89c95f2d4c41e38249)) (n 25 (l 8 0xe6caa995c50b349df7c41e38) (l 9 0xdf3e6caa989c95f2d4349c41e38))))) (n 37 (n 52 (l 7 0xdf1bdb899a962d4349b2c) (n 47 (l 7 0x899a962d4809dc4c41b2c) (l 9 0xceade024d5b8e6c66211b2d4c41))) (n 47 (n 32 (l 8 0x899a962d150ec41b2c1040c3) (n 11 (n 22 (l 7 0xdf7134c41243b2c65938e) (n 1 (l 7 0x7d9dc4243b2caaa71c38e) (l 8 0xd04df17d9243b2caaa71c38e))) (n 22 (l 8 0xdf7134c4189950e243b2c451) (n 1 (l 8 0x7d989c50edc4243b2caaa451) (l 9 0xd04df17d989c50e243b2caaa451))))) (n 52 (n 13 (l 8 0x8a271b7d9df1aa92d4b2c0c3) (l 9 0x8997db716df1aa92d150e243b2c)) (n 13 (n 32 (l 8 0xe6cbaa8992d4cc3c41e386db) (n 51 (l 8 0xe6c89c6df2d4c41e38baea69) (n 34 (l 8 0xdeee6caa97dbc41e385140c3) (l 9 0xdeee6caa971b7d950bc41e380c3)))) (n 32 (l 9 0xe16aaee6c8992d150e6c4cc3c41) (n 22 (n 55 (l 8 0xe6c8992d150e243a696db041) (l 9 0xcc326ee6c662a6911b2d150ec41)) (n 51 (l 9 0xe6c89ca446df2d150eb89c41e38) (n 4 (l 9 0xe6cbaa7d989c2d150e243c41e38) (n 11 (l 9 0xdeee6caa971b7d9243c41e3838e) (n 46 (n 25 (l 8 0xe6c71b50ec41e38a694510c3) (l 9 0xe6c89c6df50ec41e38a694510c3)) (n 49 (l 9 0x8a271b7d9aa950e243e38b2c451) (n 25 (l 9 0xe6caa971b50e243e38df7451041) (l 10 0xe6caa989c6df50e243e38df7451041)))))))))))))))

private theorem c13 : P 260036860503550746 11 := chk_P d13 260036860503550746 11 (by decide +kernel)

private def d15 : Cert :=
  n 8 (n 57 (n 28 (l 7 0x50b5c3df78c1b6d65934d) (l 8 0xde09435db8992d48c1b6d34d)) (n 34 (l 8 0xdf7834c41b6c9435db510bcd) (n 32 (n 1 (l 7 0xb6c6506dbbcd50b94379e) (l 8 0xc6db236506dbbcd50b94379e)) (n 1 (n 27 (l 7 0xb6c65050b943df779e34d) (l 8 0xb6c95c0d7650bcd50bdf779e)) (n 27 (n 16 (n 35 (l 6 0xc6d943d3479e34d2cb) (l 7 0xdf1b6c943d3479e34d2cb)) (n 35 (l 7 0xc6d50b943d3479e65934d) (l 8 0xdf1b6c50b943d3479e65934d))) (n 3 (n 16 (n 35 (l 6 0xc6dbcdd3479e71c2cb) (l 7 0xdf1b6cbcdd3479e71c2cb)) (n 35 (l 7 0xc6dbcd50bd3479e71c659) (l 8 0xdf1b6cbcd50bd3479e71c659))) (n 16 (n 35 (l 7 0xc6d95cbcdd3479e5d72cb) (l 8 0xdf1b6c95cbcdd3479e5d72cb)) (n 35 (l 8 0xc6d95cbcd50bd3479e6595d7) (l 9 0xdf1b6c95cbcd50bd3479e6595d7))))))))) (n 57 (n 23 (n 34 (l 7 0x95fdc4349e38b6d514041) (l 8 0x95c7d950bdc43498c1e38b6d)) (n 31 (n 13 (l 7 0x89c2d4e38df7b6d0c3041) (l 8 0x89c2d150edc4243e38b6d041)) (n 13 (l 8 0xde071b8992d49438c1e38b6d) (n 28 (l 8 0x44b50edc42438c1e38b6d659) (n 11 (l 8 0xde011b24394e8c1e38b6d659) (l 9 0xde011b89950e2439518c1e38b6d)))))) (n 31 (n 13 (l 8 0xe38d01c77b6c89c5105c32c2) (n 11 (n 49 (l 7 0xe2f5ce0c9d04b2c71c410) (l 8 0xe2fb6c5ce0c9dc4d0171c410)) (n 23 (n 49 (l 7 0xe2f89c510d04b2c249082) (l 8 0xe2fb6c89c510dc4d01249082)) (n 49 (l 8 0xe2f89c45050ed04243b2c082) (l 9 0xe2fb6c89c45050edc4243d01082))))) (n 13 (n 34 (l 8 0xde0c41d38b6c9435db510082) (n 32 (n 1 (n 2 (l 6 0xb6c510943e3879e6db) (l 7 0xb6c65050b943e3879e6db)) (n 2 (l 7 0xc6db23510943e3879e6db) (l 8 0xc6db2365050b943e3879e6db))) (n 1 (n 2 (n 3 (l 6 0xb6c71b510e38df779e) (l 7 0xb6c95c6d7510e38df779e)) (n 3 (l 7 0xb6c71b65050be38df779e) (l 8 0xb6c95c6d765050be38df779e))) (n 2 (n 3 (l 7 0xdf7c6db23e3471b51079e) (l 8 0xdf7c6db23e3495c6d751079e)) (n 3 (l 8 0xdf7c6db23e3471b65050b79e) (l 9 0xdf7c6db23e3495c6d765050b79e)))))) (n 23 (n 34 (n 49 (l 7 0xe2f510d04b2c965249082) (l 8 0xe2fb6c510dc4d01965249082)) (n 1 (n 2 (l 7 0xe2fb6c95c510dc479e249) (l 8 0xe2fb6c95c65050bdc479e249)) (n 55 (n 2 (l 7 0xd34e2fb6c95c51079e249) (l 8 0xd34e2fb6c95c65050b79e249)) (n 2 (l 8 0xe2fc6db2395c510d0479e249) (l 9 0xe2fc6db2395c65050bd0479e249))))) (n 34 (n 52 (l 8 0x96545050edf1b6cbdb0c9082) (n 37 (l 8 0xe38bdb137b6c510809c41082) (l 9 0xe2fb6c6c4de045050e243c41082))) (n 32 (n 11 (n 1 (l 7 0xe2fb6c6506c438e94379e) (l 8 0xe2fc6db236506c438e94379e)) (n 16 (n 1 (l 7 0xe2fb6c6c438e94379e082) (l 8 0xe2fc6db236c438e94379e082)) (n 37 (l 8 0xc71b6c8c1e2f6c464279e514) (n 1 (l 8 0xe2fb6c50e6c464279e4510c3) (l 9 0xe2fc6db2350e6c464279e4510c3))))) (n 37 (n 1 (n 2 (l 7 0xe38bdb137b6c51079e249) (l 8 0xe38bdb137b6c65050b79e249)) (n 4 (l 8 0x6594142c2e2fc6db2379e249) (n 2 (l 8 0xdf7c6db23e34bdb51079e249) (l 9 0xdf7c6db23e34bdb65050b79e249)))) (n 1 (n 11 (l 8 0xe2fb6cdc46dc65024379e38e) (l 9 0xe2fb6cdc46dc45050e24364279e)) (n 4 (n 11 (l 8 0xe2fc6db2365024379e71c38e) (l 9 0xe2fc6db2345050e24364279e71c)) (n 11 (n 27 (l 8 0xdf7c6db23e3465024379e38e) (n 35 (l 8 0xd34e2fc6d65024379e71c38e) (l 9 0xdf1d34e2fb6c65024379e71c38e))) (n 16 (n 27 (l 8 0xdf7c6db23e3424379e38e082) (n 35 (l 8 0xd34e2fc6d24379e71c38e082) (l 9 0xdf1d34e2fb6c24379e71c38e082))) (n 27 (l 9 0xdf7c6db23e3450e24364279e451) (n 35 (l 9 0xd34e2fc6d50e24364279e71c451) (l 10 0xdf1d34e2fb6c50e24364279e71c451))))))))))))))

private theorem c15 : P 257461839700650782 11 := chk_P d15 257461839700650782 11 (by decide +kernel)

private def d17 : Cert :=
  n 31 (n 4 (n 23 (l 7 0xced89c2d4e38d75249041) (n 11 (n 3 (l 6 0xbade38d7571c38e041) (l 7 0xcedb89e38d7571c38e041)) (n 3 (l 7 0xbad89c50ee38d75451041) (l 8 0xced89c50eb89e38d75451041)))) (n 23 (l 8 0xdf3b6989c2d4349981e38d75) (n 9 (l 8 0xdf3b6989c2d150e981e38d75) (n 11 (l 8 0xdeeb6938dcc3981e38d7571c) (l 9 0xdeeb6989c50e351cc3981e38d75))))) (n 23 (n 4 (l 8 0xced6628c1c387252d4d75249) (n 34 (l 8 0xe08df7ceda6524dc01d75514) (n 48 (l 8 0xdf78e9966659cc824d50bd75) (l 9 0xde3a6d06695ce08cd924d50bd75)))) (n 37 (n 4 (l 8 0xc30e16b736628c12d4809d75) (n 51 (l 8 0xe38c018e258d2602d4d756db) (n 9 (l 8 0xe385adc018f78992d4d756db) (l 9 0xc2d063de08992d458de08d756db)))) (n 48 (n 4 (l 7 0xcd98a3bae2602d4d75596) (n 9 (l 8 0xdf78e9cd98a62d4d756db596) (l 9 0xdee8e98268992d458dcc8d756db))) (n 4 (n 34 (l 8 0xe16b6ecc326050ed75451041) (l 9 0xe16b6e720243cd944b50e8c1d75)) (n 8 (n 34 (n 45 (l 7 0xde0d756db51434d0c3041) (l 8 0xdee82958dd756db5140c3041)) (n 32 (l 8 0xbad58d50b8c1d756db6590c3) (n 22 (l 8 0xdee8e906650bd756db6590c3) (n 35 (l 8 0xbad71b50bd759a665934d0c3) (l 9 0xdeeb6971b50b981d7565934d0c3))))) (n 32 (n 11 (l 8 0xe16b6e34e659cc38c1d756db) (l 9 0xe16b6e89950e351cc38c1d756db)) (n 34 (n 13 (l 8 0xdeeb69cc3e38d756db514041) (n 45 (l 8 0x50e243e38df7d756db451041) (n 3 (l 8 0xdeee1650ed75a696db451041) (l 9 0xdf3e1650eb89d75a696db451041)))) (n 13 (n 51 (l 7 0xa6306671b50be38d75bae) (n 35 (l 8 0xbad71b50be38d759a66590c3) (l 9 0xdeeb6971b50b981e38d756590c3))) (n 45 (l 9 0xde306671b44b50e243e38d75659) (l 10 0xdee8e9066e1671b243cd944b50ed75))))))))))

private theorem c17 : P 119735087990467354 11 := chk_P d17 119735087990467354 11 (by decide +kernel)

private def d19 : Cert :=
  n 13 (n 45 (l 8 0xe38eb7722981d355105c32c2) (n 52 (l 8 0xebadf17229ac5105c32c2a69) (n 11 (n 49 (l 7 0xcc35eeb26e38a6971c410) (n 3 (l 7 0xdeed6c981e38a6971c410) (l 8 0xdf3d6cb97981e38a6971c410))) (n 55 (l 8 0xd6c89c5105c3981e38a69082) (n 38 (l 8 0xd71cc35eee38e9c510a69082) (l 9 0xeb8cc35eed6c722510c41a69082)))))) (n 46 (n 11 (n 38 (l 7 0xd71e214dccc3a6941038e) (l 8 0xd6ce214dca44cc3c4141038e)) (n 38 (n 19 (l 7 0xd71450e8ecc3a69861082) (l 8 0xd71e21e9c394411cc3a69082)) (n 19 (l 8 0xd6c8a1450e8ea44cc3c41082) (n 58 (l 8 0xd6c8a1514411a44cc3c41082) (l 9 0xd6ce2189c45050ea44cc3c41082))))) (n 11 (n 47 (n 23 (n 49 (l 6 0xd04b2c86171c410249) (l 7 0xb6cdc4d0186171c410249)) (n 49 (l 7 0x713d04243b2c86141038e) (l 8 0xb6c713dc4243d0186141038e))) (n 52 (l 8 0xdf1b69b267135ce0c9861410) (n 45 (l 8 0xe214dc5ce0c9dc4981d75410) (n 3 (l 8 0xd6c981c77129e214dc41038e) (n 4 (l 8 0xd6ce214dc5cec41cf3410249) (n 19 (n 49 (l 7 0xb26cf3a6986141038e249) (l 8 0xdf3d6c981a6986141038e249)) (n 49 (l 8 0xb26e215cecf3a6971c410249) (l 9 0xdf3d6ce215ce981a6971c410249)))))))) (n 38 (n 19 (n 51 (l 7 0xd71450e8ea69861249082) (l 8 0xdf1d74b69450e8e243861082)) (n 51 (n 14 (l 7 0xd71e21450a6971c249082) (l 8 0xd71e21e9c5d1414a69249082)) (n 58 (l 8 0xd34d71b695d14140c9861082) (n 23 (l 8 0xdf1d74b69e2151071c249082) (l 9 0xdf1d74b69e2145050e24371c082))))) (n 51 (n 19 (l 8 0xd6c8a1450e8ea44c41249082) (n 14 (l 8 0xd6ce2189c450a44c41249082) (n 16 (n 28 (l 7 0xd6ce21a44c415d7249082) (l 8 0xeb8d6c862a44c415d7249082)) (n 28 (l 8 0xd6ce215d1a44c41514249082) (l 9 0xeb8d6c8625d1a44c41514249082))))) (n 56 (n 49 (l 8 0x5d745050e89c0c9a44b2c082) (n 23 (l 8 0xdc4a6db3589c510249082041) (l 9 0xdc4a6db3589c45050e243082041))) (n 23 (n 49 (l 8 0xd04a6fe9c8a1510b2c249082) (n 4 (l 8 0xd6fb2de9c8a1510249082041) (n 53 (l 8 0xb69df7e9c8a1510249082041) (l 9 0xbe9b6cdf7e9c8a1510d01249082)))) (n 49 (n 20 (l 8 0xd04a6fe9c8a1243b2c451082) (l 9 0xd04a6f8a1713450e8e243b2c082)) (n 4 (n 20 (l 8 0xd6fb2de9c8a1243451082041) (l 9 0xd6fb2d8a1713450e8e243082041)) (n 20 (n 53 (l 8 0xb69df7e9c8a1243451082041) (l 9 0xbe9b6cdf7e9c8a1243d01451082)) (n 28 (n 53 (l 8 0xb69450243df786138e082041) (l 9 0xbe9b6c450243d01df786138e082)) (n 53 (l 9 0xb698a1450df7e8e2434d3082041) (l 10 0xbe9b6c8a1450df7e8e243d014d3082))))))))))))

private theorem c19 : P 412908698598074910 11 := chk_P d19 412908698598074910 11 (by decide +kernel)

private def d20 : Cert :=
  n 13 (n 28 (n 51 (n 1 (l 7 0xd6cb975102c2e38a6979e) (l 8 0xd71a63b26b975102c2e3879e)) (n 1 (n 2 (l 7 0xdeed6cb695105c3e3879e) (l 8 0xdeed6cb6965050be085c379e)) (n 44 (n 2 (l 7 0xe38d2edf15105c3a6979e) (l 8 0xd2edf165050be085c3a6979e)) (n 46 (n 2 (l 7 0xd71a63510e389a679e0c3) (l 8 0xd71a6365050be089a679e0c3)) (n 2 (l 8 0xde3a6dc75d385105c39a679e) (n 49 (l 8 0xa6365050bd34e085c39a679e) (l 9 0xd74de3a6d65050be085c39a679e))))))) (n 45 (n 34 (l 8 0xeb8de09435db510202d75d01) (n 32 (n 2 (l 7 0xeb85109438c1d7579e6db) (n 58 (l 7 0x5109438c1d7579e6db208) (l 8 0x65050be089438c1d7579e6db))) (n 58 (l 8 0xd749a60639435db51020279e) (n 1 (n 2 (l 7 0x9435db510e38df7d7579e) (l 8 0x9435db65050be08df7d7579e)) (n 2 (l 8 0xe38d35de39a69435db51079e) (l 9 0xd74de39a69435db65050be0879e)))))) (n 52 (n 34 (l 8 0xebadf1c039695db510088b2c) (n 2 (l 8 0xebadf18e9b269435db51079e) (n 3 (n 35 (n 11 (l 6 0x650c719a679e6db208) (l 7 0xe99414c719a679e6db208)) (n 58 (l 7 0xb26510c71a6979e6db208) (l 8 0xdf1b2665050ba6979e6db208))) (n 35 (n 11 (l 7 0x9a56d7650c71c3079e208) (l 8 0x9a5e996d7414c71c3079e208)) (n 58 (l 8 0xb269696d7510c71c3079e208) (l 9 0xdf1b269696d765050bc3079e208)))))) (n 55 (n 2 (l 8 0xd6c89ea699435db510981e38) (l 9 0xd6c981c0396965050b89e5dbe08)) (n 25 (n 1 (l 8 0xd6ca60bae9435db50be0879e) (n 23 (l 8 0xb2c9a5a63d7150bc30e0879e) (n 37 (l 8 0xd71b2350bc30e0882079e6db) (n 44 (l 8 0xa6050be08c03c71bae79e6db) (l 9 0xd719a0a6350be08c03bae79e6db))))) (n 38 (n 2 (l 8 0xeb8d71a63cc3bae5db51079e) (n 3 (l 8 0xd71a63e8b510e08bae79e6db) (l 9 0xd71cc8e30a63bae5dbe8b51079e))) (n 3 (n 11 (n 35 (l 7 0xd71e08bae82079e6db410) (l 8 0xd6ca60e08c41bae79e6db410)) (n 35 (l 8 0xeb8d71510202bae82079e6db) (l 9 0xeb8d6ca6089e510202c41bae6db))) (n 11 (n 1 (l 8 0xe38233d6cba5a605db79e410) (l 9 0xd71cc8e30ba5b23a605db79e410)) (n 35 (l 9 0xeb8c02233d71ba58205db51079e) (l 10 0xeb8c02233071d6cba5a6089e5db510)))))))))) (n 23 (n 34 (n 8 (l 8 0xebadf1d34070b6cd6fa65510) (n 45 (l 8 0xeb8bf5510dc4d01965249082) (n 52 (l 8 0xebadf1befa65510c02b2c249) (l 9 0xeb8bf3d6cdc4a65510c41c02249)))) (n 51 (n 1 (n 11 (l 7 0xd6ce2195ca4479e410249) (n 37 (l 7 0xeb8d6c51079e249104082) (l 8 0xd6ce21e9c510a4479e249082))) (n 37 (n 11 (l 7 0xd71e30b2379e410249104) (l 8 0xeb8d71b23510c0279e249104)) (n 11 (n 44 (l 7 0xe21c1ca44c7179e410249) (l 8 0xd71984a63e21c1c79e410249)) (n 44 (l 8 0xe21e9c510a44c02c7179e249) (l 9 0xd71984a63e21e9c510c0279e249))))) (n 56 (n 35 (n 2 (l 7 0xd75c6d95c51098479e249) (l 8 0xd75c6d95c65050b98479e249)) (n 38 (n 49 (l 7 0x6594142c2a6979e71c249) (n 2 (l 7 0xb69510df7d7579e71c249) (l 8 0xb6965050bdf7d7579e71c249))) (n 49 (l 8 0x6594142c295ca44b2c79e249) (n 41 (n 2 (l 7 0xd6c510df779e71c249041) (l 8 0xd6c65050bdf779e71c249041)) (n 2 (l 8 0xd75b2d95c510dc479e249041) (l 9 0xd75b2d95c65050bdc479e249041)))))) (n 1 (n 41 (n 58 (l 6 0xd6c51024920286179e) (n 2 (l 7 0xd6c510df786179e71c249) (l 8 0xd6c65050b248df786179e71c))) (n 58 (l 8 0xd6fb2d96151024910420279e) (n 2 (l 8 0xd6fb2d86195c510dc479e249) (l 9 0xd6fb2d86195c65050bdc420979e)))) (n 4 (n 2 (l 8 0xd6fc6db23e9c96151079e249) (n 28 (l 8 0xd6fc6db2365050b86179e249) (n 44 (n 11 (l 7 0x961650c71c30bef79e249) (l 8 0x961e99414c71c30bef79e249)) (n 11 (l 8 0xc71b70d6f9616508e379e249) (l 9 0xc71b70d6f961e994148e379e249))))) (n 2 (n 37 (l 8 0xc6db23dfad34d6f51079e249) (n 44 (l 8 0xdf1be9e9c510d3486179e249) (n 41 (l 8 0xdf1d74e9c5109a686179e249) (l 9 0xd74c6dbe6de3e9c51086179e249)))) (n 37 (n 53 (l 7 0xeba65050bc2dde324879e) (n 45 (l 8 0xeba65050bde3248d34bef79e) (n 55 (l 8 0x65050b248d34c30befb2c79e) (n 11 (l 8 0xb23650248d34c71c30bef79e) (l 9 0xb23e99414248d34c71c30bef79e))))) (n 44 (n 58 (l 8 0xbe9510248d34c71c3086179e) (l 9 0xdf1be9c1c65050b248d3486179e)) (n 58 (l 9 0xd34d71b70be6a6351024886179e) (n 41 (l 9 0xdf1d74c1c65050b2489a686179e) (l 10 0xd74c6dbe6de3c1c65050b24886179e))))))))))) (n 28 (n 8 (n 1 (n 45 (l 7 0xd6f65050bdf786179e0c3) (l 8 0xdeed6cbe965050b86179e0c3)) (n 44 (l 8 0xd2edf1be965050b86179e0c3) (n 46 (l 8 0xd71a6365050b9a686179e0c3) (n 41 (l 8 0xdf1d7465050b9a686179e0c3) (l 9 0xd74c6dbe6de365050b86179e0c3))))) (n 47 (n 1 (n 11 (l 7 0xb6c650dc424386179e38e) (l 8 0xb6c45050edc424364286179e)) (n 11 (n 55 (l 7 0xb6c650243d3486179e38e) (l 8 0xc6db23650d0424386179e38e)) (n 16 (n 55 (l 7 0xb6c243d3486179e38e082) (l 8 0xc6db23d0424386179e38e082)) (n 55 (l 8 0xb6c50e243642d3486179e451) (l 9 0xc6db2350ed0424364286179e451))))) (n 52 (n 11 (n 35 (l 7 0xc6d6502439a686179e38e) (l 8 0xdf1b69b2665024386179e38e)) (n 16 (n 35 (l 7 0xc6d2439a686179e38e082) (l 8 0xdf1b69b2624386179e38e082)) (n 35 (l 8 0xc6d50e2436429a686179e451) (l 9 0xdf1b69b2650e24364286179e451)))) (n 45 (n 11 (n 1 (l 7 0xe21650dc4243d7579e38e) (l 8 0x984de3e21650243d7579e38e)) (n 16 (n 1 (l 7 0xe21dc4243d7579e38e082) (l 8 0x984de3e21243d7579e38e082)) (n 1 (l 8 0xe2150edc4243642d7579e451) (l 9 0x984de3e2150e243642d7579e451)))) (n 55 (n 11 (l 8 0xd6ce21650243981a6979e38e) (l 9 0xd6ce2145050e243642981a6979e)) (n 1 (n 11 (l 8 0xcc326ed6ce21650a4479e38e) (l 9 0xcc326ed6ce2145050ea4464279e)) (n 11 (n 44 (l 8 0xcc326ee21650a44c7179e38e) (l 9 0xd71cc326e984a63e2165079e38e)) (n 16 (n 44 (l 8 0xcc326ee21a44c7179e38e082) (l 9 0xd71cc326e984a63e2179e38e082)) (n 44 (l 9 0xcc326ee2150ea44642c7179e451) (l 10 0xd71cc326e984a63e2150e64279e451)))))))))) (n 56 (n 37 (n 55 (n 11 (l 7 0xd75b2d65079e6db249041) (l 8 0xd75b2d89e5106426db249041)) (l 9 0xd71b6ccd94142c28c189e8096c4)) (n 55 (n 11 (l 8 0xd6cb6965024398179e6db38e) (l 9 0xd6cb6989e45050e2436429816db)) (n 34 (n 45 (l 8 0x45050e6c4820243d75082041) (l 9 0xcc326ed6c82911b45050ec41082)) (n 45 (n 11 (l 8 0x8c19a011b650243d7579e38e) (l 9 0x8c19a011b45050e243642d7579e)) (n 38 (n 11 (l 8 0xd71cc326ea6365079e6db38e) (l 9 0xd71cc326ea6345050e64279e6db)) (n 9 (l 9 0x4502c2673d6cc418e911b50e79e) (n 11 (n 35 (l 8 0xd716506c4cc3bae82079e38e) (l 9 0xd6ca6011b650cc3c41bae79e38e)) (n 16 (n 35 (l 8 0xd716c4cc3bae82079e38e082) (l 9 0xd6ca6011bcc3c41bae79e38e082)) (n 35 (l 9 0xd7150e6c4cc3642bae82079e451) (l 10 0xd6ca6011b50ecc3642c41bae79e451)))))))))) (n 37 (n 25 (n 1 (l 8 0xdf78092046efd6cb5650b79e) (n 4 (l 8 0xc71d6fb23c30b5650b80979e) (n 45 (l 7 0xd75d20de3bdb50b24879e) (n 53 (l 8 0x8e3de050b248c3079e6db596) (l 9 0xd20df18ecbdb50b248c3079e596))))) (n 55 (l 9 0xd74b2dc0108b89ebdb590513209) (n 45 (n 11 (l 8 0xd6f6c4d2024806379e4d3410) (n 52 (l 8 0x8e389ebdb4d3510249202eba) (l 9 0xd6f89e4d35108096c42028c1eba))) (n 52 (l 9 0xe8b0b0b2389ebdb590513209c71) (n 2 (n 35 (l 8 0xcefd714d35108096c4eba79e) (l 9 0xcefd6c89e4d35108096c4c41eba)) (n 1 (l 9 0xcf3bdb204d6c260e8b89e590513) (n 8 (l 9 0xd71b23e8b89ebdb590513c30820) (l 10 0xcefd71b23e8b89e5905138096c4c30)))))))) (n 45 (n 34 (l 9 0xd6f6c4de0e8e513411243202d01) (n 4 (n 11 (l 8 0xd6f8604d36502438c179e38e) (l 9 0xd6f860e8e5134112436428c179e)) (n 32 (n 11 (l 8 0xd75bdb4d36503888c179e0c3) (n 25 (l 7 0xd75bdb50e2118c179e0c3) (l 9 0xd75bdbe8e5134112028c179e0c3))) (n 8 (n 1 (l 8 0x4d365050beb7d6f6e179e0c3) (l 9 0x653510e8bd74be6de36e179e0c3)) (n 11 (n 1 (l 8 0xd6f6e14d3650243df779e38e) (l 9 0xd74be6de36e14d365024379e38e)) (n 25 (l 9 0xd34d6f9818f76e150e24379e451) (n 1 (l 9 0xd6f6e1df7e8e51341124379e082) (l 10 0xd74be6de36e1e8e51341124379e082)))))))) (n 55 (n 2 (n 38 (l 8 0xd7485b4504d350e243a6979e) (l 9 0xd6cbe96e189e4504d350e243d01)) (n 34 (l 9 0xc11388243074d6ca69bdb416513) (n 16 (n 47 (n 48 (l 7 0x248d34b2c86179e4d32cb) (l 8 0x388243d01b2c86179e4d32cb)) (n 1 (l 8 0xd6c85b388243a6979e4d32cb) (n 3 (l 8 0xd74b2685b388a6979e4d32cb) (l 9 0xd74b2685bc0e209a6979e4d32cb)))) (n 47 (n 48 (l 8 0x65350b248d34b2c86179e596) (n 8 (l 8 0x65350bd01b2c86179e5960c3) (l 9 0x65344b50e243d01b2c86179e596))) (n 48 (l 9 0xd74b2685b65350b248a6979e596) (n 8 (n 1 (l 8 0xd6c85b65350ba6979e5960c3) (l 9 0xd74b2685b65350ba6979e5960c3)) (n 20 (n 1 (l 8 0xd6c85b243a6979e659596451) (l 9 0xd74b2685b243a6979e659596451)) (n 1 (l 9 0xd6c85b65344b243a6979e59638e) (l 10 0xd74b2685b65344b243a6979e59638e))))))))) (n 8 (n 34 (l 9 0xc41d2ed6c829bdb590513c03eba) (n 1 (n 47 (l 8 0xeba65350b860416b2c79e0c3) (n 16 (l 8 0xd6ca6085be8bbae79e4d30c3) (n 11 (l 8 0xd6ca6085b653bae79e5960c3) (l 9 0xd6ca6085be994d4bae79e5960c3)))) (n 47 (n 16 (l 8 0xb23d34821e8bc03c7179e4d3) (n 11 (l 8 0xb23d34821653c03c7179e596) (l 9 0xb23d34821e994d4c03c7179e596))) (n 32 (n 16 (l 8 0xd71b23e8bc03bae79e6db4d3) (n 11 (l 8 0xd71b23653c03bae79e6db596) (l 9 0xd71b23e994d4c03bae79e6db596))) (n 16 (l 9 0xd71d2ea63b2685be8bc0379e4d3) (n 44 (n 11 (l 8 0xd2e85b653c03c71a6979e596) (l 9 0xd2e85be994d4c03c71a6979e596)) (n 11 (l 9 0xd71d2ea6385b653c039a679e596) (l 10 0xd71d2ea6385be994d4c039a679e596)))))))) (n 25 (n 1 (n 47 (l 8 0x86044b50e243b2c79e596104) (n 9 (l 7 0xd6ca446e144b50e79e596) (n 4 (l 8 0xd6c86044b50ebae79e5960c3) (l 9 0xd6ca6085b44b50ebae79e5960c3)))) (n 32 (l 9 0xd71beeb2344b50e6c4c0379e596) (n 47 (n 48 (l 8 0xb2350bd04c7186179e596249) (l 9 0xb2344b50ed04243c7186179e596)) (n 4 (l 9 0xd7144b50ec0326eb2386179e596) (n 44 (n 48 (l 8 0x85b50bd34b89c71a6979e596) (l 9 0xd2e85b44b50e243c71a6979e596)) (n 48 (l 9 0xd34d71a6385b50bb899a679e596) (l 10 0xd71d2ea6385b44b50e2439a679e596))))))) (n 38 (n 11 (n 3 (l 8 0xd71d2ea6385b59079e4d338e) (l 9 0xd33d71a6385b590c0eb8979e4d3)) (n 48 (l 9 0xd33d71a6385b590513b89eba79e) (n 16 (n 52 (l 8 0xa6385be8e243c7179e4d3082) (l 9 0xd71cc326ea6385be8e79e4d3082)) (n 52 (l 9 0xa6385be8e513243582c7179e451) (l 10 0xd71cc326ea6385be8e51358279e451))))) (n 52 (n 11 (l 9 0xbe98ec6e1590c0e0c9c7179e4d3) (n 48 (l 9 0xbe98ec6e189e590513ebac71249) (l 10 0xbe98ec6e189ee8e513411243582c71))) (n 11 (n 47 (l 9 0xc418ec860590243c0e79e4d3104) (n 1 (n 9 (l 8 0xd6ca446e1590cf379e4d338e) (n 4 (l 8 0xd6c860590cc3bae79e4d338e) (l 9 0xd6ca6085b590cc3bae79e4d338e))) (n 3 (n 41 (l 8 0xc71d6c85b590bae79e4d338e) (l 9 0xd71b238605906c4bae79e4d338e)) (n 32 (l 9 0xd71b23590c0e6c4cf3bae79e4d3) (l 10 0xd71b23a446e1590c0eb89cf379e4d3))))) (n 47 (n 48 (l 9 0xb2386189e590513809ebac71104) (l 10 0xc418ec86089ee8e513411243582104)) (n 48 (n 32 (l 9 0xd71b2389e5905136c4ebacf3bae) (l 10 0xd71b23a446e189e590513b89ebacf3)) (n 35 (l 10 0xd71cc326e821e8e5134116c458279e) (n 9 (l 10 0xd6ca446e189ee8e513411582c41cf3) (n 16 (n 33 (l 9 0xd6ce8ea44cc3c41bae79e4d3082) (l 10 0xd6ca6089e11be8ecc3c41bae4d3082)) (n 33 (l 10 0xd6ce8e513a44cc3582c41bae79e451) (l 11 0xd6ca6089e11be8e513cc3582c41bae451))))))))))))))))))

private theorem c20 : P 413190350914153246 12 := chk_P d20 413190350914153246 12 (by decide +kernel)

private theorem c18 : P 413190353061636894 12 :=
  P_step 413190353061636894 31 11 412908698598074910 413190350914153246 (by decide +kernel) (by decide +kernel) c19 c20

private theorem c16 : P 557305541137492766 12 :=
  P_step 557305541137492766 57 11 119735087990467354 413190353061636894 (by decide +kernel) (by decide +kernel) c17 c18

private theorem c14 : P 557309939184003870 12 :=
  P_step 557309939184003870 42 11 257461839700650782 557305541137492766 (by decide +kernel) (by decide +kernel) c15 c16

private theorem c12 : P 557310488939817758 12 :=
  P_step 557310488939817758 39 11 260036860503550746 557309939184003870 (by decide +kernel) (by decide +kernel) c13 c14

private theorem c10 : P 557310488956594974 12 :=
  P_step 557310488956594974 24 11 557152149290314508 557310488939817758 (by decide +kernel) (by decide +kernel) c11 c12

private theorem c8 : P 557310488958692126 12 :=
  P_step 557310488958692126 21 11 521261899481443100 557310488956594974 (by decide +kernel) (by decide +kernel) c9 c10

private theorem c6 : P 558436388865534750 12 :=
  P_step 558436388865534750 50 11 482347983992146714 557310488958692126 (by decide +kernel) (by decide +kernel) c7 c8

private theorem c4 : P 558436457585011486 12 :=
  P_step 558436457585011486 36 11 486339035107314458 558436388865534750 (by decide +kernel) (by decide +kernel) c5 c6

private theorem c2 : P 558436457585273630 12 :=
  P_step 558436457585273630 18 11 517901586881653022 558436457585011486 (by decide +kernel) (by decide +kernel) c3 c4

private def d23 : Cert :=
  n 39 (n 28 (n 51 (l 7 0xe24e79c5a5ceecb7dfd84) (l 8 0xe6fe3292ad04d9fc5a5ceecb)) (n 56 (l 8 0x95f397604da22fb1f9ceac5a) (n 51 (l 8 0xc1f397604da22fb1f9964c5a) (n 57 (n 14 (l 7 0xaa4efb2e2d9f118cb269a) (n 31 (l 7 0xaa4efb2e25d7604cb269a) (l 8 0xc2a925efb2e2d84617cb269a))) (n 4 (n 11 (l 7 0xc30aa495fcb2c5a397bef) (n 14 (l 7 0xaa4c5ac87efbbef8a27df) (n 31 (l 7 0xaa4c5ac87efbbef8a25d7) (l 8 0xc2a925c5ac87efbbef8a25d7)))) (n 11 (l 8 0xc2a9257f639762fcb2c5ad34) (n 14 (l 8 0xaa48a2d9fc5abd8c87efbd34) (n 31 (l 8 0xaa4c5abef617c87efbd348a2) (l 9 0xc2a925da2c5abef617c87efbd34))))))))) (n 57 (n 34 (n 48 (l 7 0xcf29645d7604efbd7569a) (n 36 (l 7 0xcf25ce604efbd757df69a) (l 8 0xe32d6aced95f397604efb69a))) (n 36 (l 8 0x7185cec1fdb5cf2126ecb69a) (n 48 (l 8 0xcf2d75d849a58da617ecba28) (n 31 (l 8 0xe32d6aced98461c5ceecb69a) (n 4 (l 8 0xe32d6aced95c8da397ecba28) (n 37 (l 8 0xd75dadceacb88da617ecba28) (l 9 0xe32ceddb5aa68da7185ceecba28))))))) (n 36 (n 28 (n 53 (l 7 0xcf25ceecb9848617df69a) (l 8 0xd049afcf2d9fc5a5ceecb861)) (n 53 (n 11 (l 7 0xcf29846217dfc0e5d369a) (n 14 (n 4 (l 6 0xcf28a1efb7df69a4d3) (l 7 0xcf29a2858efb7df69a4d3)) (n 24 (l 7 0xcf29a2c1fefbeba69a4d3) (l 8 0xcf28a1c1f5d3984efbeba69a)))) (n 4 (l 8 0xecb1f2cef8a1e8ec1fc5a5d3) (n 11 (l 8 0xd34cf2be6621d9fc5ac0e5d3) (n 14 (n 34 (l 7 0xd33c5abd8c87efb7df4d3) (l 8 0xd33be6621d9fc5ac87efb4d3)) (n 24 (l 8 0xeb6d337f08a6c5ac87efb4d3) (l 9 0xeb6d337f0be68a1c5a5d3c87efb))))))) (n 28 (n 49 (n 4 (l 7 0xe38bf3aa18dfed05ce2c2) (n 42 (l 7 0xd34e2fdb67e308bed05ce) (l 8 0xd33be6db67e3e2108bed05ce))) (n 51 (l 8 0xdb57e8126e218da08bed05ce) (n 54 (l 8 0xbe6aa1e348dac905ceecba28) (n 56 (l 8 0xd6aa1f8daed05ce9842c2b6d) (n 38 (n 2 (l 7 0xd74a1f8daed05ceb6d861) (l 8 0xd74a1f8dac905ceecbb6d861)) (n 53 (n 2 (l 7 0xa1f8daed05ceb6d861104) (l 8 0xa1f8dac905ceecbb6d861104)) (n 2 (l 8 0xaa1a1f8daed05ced04befb6d) (l 9 0xaa1a1f8dac905ceecbd04befb6d)))))))) (n 42 (n 50 (l 8 0xecb8a87e5397d0462fdad8da) (n 54 (l 8 0xd34e2fc686173a56a3ed02c7) (n 11 (l 8 0xe2fd046173a57e88dac6d410) (n 24 (l 8 0xa228dfc5ae34ed094eb47082) (n 31 (l 8 0xe2fc5aed05ceb47d048a2082) (n 49 (l 8 0xe2f8e2965397ed0d041c7082) (l 9 0xe2fa228da965397ed0b47d04082))))))) (n 54 (n 56 (l 8 0xc686a39a694e5d8ed02c7cf3) (n 50 (n 14 (l 7 0xbe66218daecbd34a284d3) (n 24 (l 7 0x9a58daecbd34c30a284d3) (l 8 0xbe69618da5d3ecbd34c30a28))) (n 14 (l 8 0xd33c68be66a3621ed02c74d3) (n 24 (l 8 0xd33c689a56a3ed02c7c304d3) (l 9 0xd33c68be66a39615d3ed02c7c30))))) (n 56 (n 11 (l 8 0x9a53976047e88dac75b73410) (n 49 (n 37 (l 7 0x8e2ed05d7604cf31c7082) (l 8 0x9a28df118ed05cecf31c7082)) (n 31 (l 8 0xd47b739a2118ed05ce69a082) (l 9 0x9a5397604d47b738a88daed0082)))) (n 11 (n 49 (l 8 0xd33be61189613b07e35d3410) (n 24 (l 8 0xd74ceda1fc0e9668dac904d3) (n 31 (n 51 (l 7 0x4d35ce984d7586169a410) (n 4 (l 7 0xd6fc904d35ceb6d86169a) (l 8 0xd74be6c904d35ceb6d86169a))) (n 51 (l 8 0xc0e9618da5d3984d75a28410) (n 14 (n 4 (l 7 0xd6f8dac90b6da288614d3) (l 8 0xd74be68dac90b6da288614d3)) (l 9 0xd34d6f984c2d9618da5d3c90a28)))))) (n 49 (n 14 (n 4 (l 7 0xcef8a18dfed04d31c7082) (n 34 (l 7 0xd33bd8ed07df4d31c7082) (l 8 0xd33be66218dfed04d31c7082))) (n 24 (n 31 (l 7 0xd339a2ed0eba4d31c7082) (l 8 0xd339a58a3ed0c02eba4d31c7)) (n 38 (l 8 0xd338df5d3ed0c02eba8611c7) (n 31 (l 8 0xcef8a15d3ed0d04eba1c7082) (l 9 0xcef9618a35d3ed0d04c02eba1c7))))) (n 14 (n 34 (n 50 (n 4 (l 6 0xd6fefbb6d7df69a4d3) (l 7 0xd74bd8efbb6d7df69a4d3)) (n 47 (l 7 0xed0b47d047df69a4d3082) (n 52 (l 7 0xed0b477df69a6184d3082) (l 8 0xd47b73ed06047df69a4d3082)))) (n 47 (l 8 0xa1f8daed0b47d04c828614d3) (n 50 (l 8 0xd74126621a1f8daefbb6d4d3) (n 4 (l 8 0xd47b73a1f8daed08614d3082) (n 7 (l 8 0xd33a1f8da858ed09a64d3082) (l 9 0xd74ceda1f8da858ed09a64d3082)))))) (n 24 (n 31 (n 50 (l 7 0xd749a2efbebab6d69a4d3) (n 7 (l 7 0xd339a2ed0eba69a4d3082) (l 8 0xd74ced9a2ed0eba69a4d3082))) (n 50 (l 8 0xd74c2da229a58daefbeba4d3) (n 34 (n 45 (l 7 0xd74ed0eba96569a4d3082) (l 8 0xd33ed0d47c02eba96569a4d3)) (n 45 (l 8 0xd749a58daed0ebaa284d3082) (l 9 0xd339a58daed0d47c02ebaa284d3))))) (n 31 (n 50 (n 38 (l 7 0xd745d3efbebab6d86169a) (l 8 0xd6f8a15d3d04efbebab6d69a)) (n 38 (n 7 (l 7 0xd335d3ed0eba86169a082) (l 8 0xd74ced5d3ed0eba86169a082)) (n 51 (l 8 0x8a15d3ed0d47eba69a104082) (l 9 0xd6f1ed8a15d3ed0d04eba69a082)))) (n 34 (n 50 (l 8 0xd6fc2d5d3d04efbeba96569a) (n 45 (l 8 0xd6f5d3ed0d04eba96569a082) (l 9 0xcef5d3ed0d47d04c02eba96569a))) (n 50 (n 38 (l 8 0xd74c2d8da5d3efbebaa28861) (l 9 0xd6fc2d9618da5d3d04efbebaa28)) (n 38 (n 45 (l 8 0xd748da5d3ed0ebaa28861082) (l 9 0xd338da5d3ed0d47c02ebaa28861)) (n 45 (l 9 0xd6f9618da5d3ed0d04ebaa28082) (l 10 0xcef9618da5d3ed0d47d04c02ebaa28))))))))))))))))

private theorem c23 : P 1116793745460250772 11 := chk_P d23 1116793745460250772 11 (by decide +kernel)

private def d25 : Cert :=
  n 27 (n 1 (n 11 (l 7 0xe6ce16aa9df7cd994edb6) (n 37 (l 7 0xe385aacf7e6c662d9430c) (l 8 0xdf3e6ce16aa9662d9150e30c))) (n 11 (n 42 (l 6 0xe34df1e6c61994edb6) (l 8 0xd33df1e6c658c0e969e16db6)) (n 25 (n 48 (l 7 0xd34e6ca65d94df7c4c596) (l 8 0xd9150e969a96e34e6cdf7c4c)) (n 42 (l 8 0xe79d381f7b1850e951da2c4c) (n 57 (l 8 0xdf3451c0e969da2518e1630c) (l 9 0xd33b1850ec11969da2e16c4cdc7)))))) (n 24 (n 11 (n 42 (l 6 0xe74e32d9fdf7c5a94e) (l 8 0xe71df3d38ca9964696c0e7f6)) (n 37 (l 8 0xe34cf2c2ae47dfbda259ac4c) (n 42 (n 49 (l 7 0xe348a27dfd91efb38e1c7) (n 7 (l 7 0xe348a2d9f45aefb38e30c) (l 8 0xef7e74e328a2d9f45a38e30c))) (n 49 (l 8 0xd33ee9e2459f8a2d91c0e1c7) (n 56 (l 8 0xe47df3ee98a2d9f45a38e30c) (n 7 (l 8 0xd33ee97d6691da2c0e92430c) (n 17 (n 51 (l 7 0xee97d6e799248a238e30c) (l 8 0xef7e74a727d69248a238e30c)) (n 31 (n 51 (l 7 0xee9e799248a269a38e30c) (l 8 0xef7e74a729248a269a38e30c)) (l 9 0xefbdf3ca9d39da2696c0e92430c))))))))) (n 7 (n 17 (n 41 (l 7 0xd33e2459f50ec4cb2c8a2) (n 56 (l 7 0xeeccea50ec4c8a27df104) (l 8 0xcefeecaa459f50ec4cd048a2))) (n 22 (n 41 (l 7 0xd33c30394da2c4cb2c924) (l 8 0xcefeec964c30394d04da2c4c)) (n 41 (l 8 0xd33e24c1fda251a397c4cb2c) (n 14 (n 51 (l 7 0xeece2469ac4c8a27dfd84) (l 8 0xe2feec92ad048a2d9f69ac4c)) (n 54 (l 8 0xe34cefc2aeec92569ac4c5d7) (n 56 (l 8 0xeeccea95f694c4c8a25d7104) (n 42 (l 8 0xeec95f694c4cd04bef8a25d7) (l 9 0xcefeecc1f964694c4cd048a25d7)))))))) (n 48 (n 41 (n 26 (l 7 0xdf7cf4e6cda22cc9245d7) (l 8 0xdf130b536899cf4e6c5d6924)) (n 49 (l 8 0xdb613450b899cefeec9645d6) (n 51 (l 8 0xefbb399645d66948a22ccd84) (n 11 (l 8 0xdf7db6134cace6f964699597) (n 4 (l 8 0xefbb32e6f9648995d669430c) (n 26 (l 8 0xef7b32d34e6f964da25d730c) (l 9 0xef7b32d34e6f9648995d6d9430c))))))) (n 22 (n 11 (n 51 (l 6 0xe6cdb612992494ec41) (n 4 (l 6 0xcace6f92494ec41659) (n 49 (l 7 0xbe992494edb6d34b2c659) (n 37 (l 6 0xcace6fd01df7db6659) (n 57 (l 7 0xca9df7db692465938e041) (l 8 0xbe9cacd01df7db692465938e)))))) (n 41 (l 8 0xdf3e6c662d9150ed01c4c924) (n 49 (l 7 0xcefeec662d04d9150e964) (n 51 (l 8 0xe6c50e9249518a2d84ec130c) (n 54 (l 8 0xef7074b32e6f92494e65930c) (n 37 (l 8 0xefbdc4d01b32e6f89951430c) (n 44 (l 8 0x89950edc4d01bef92445130c) (n 52 (l 8 0xef789950ecb2bef92445130c) (l 9 0xe6f89950edc4ec1cb292445130c))))))))) (n 37 (n 49 (l 8 0xdb6134e2f50beec899cea5d7) (n 51 (l 8 0xe6c6948a22ccd84ec1e385d7) (n 11 (n 52 (l 7 0xcac699df7db6befaaa5d7) (n 4 (l 7 0xe79bf8cac699aaa5d7041) (n 44 (l 7 0xe2f699df7db6aaa5d7041) (l 8 0xe6fe32699df7db6aaa5d7041)))) (n 52 (n 20 (l 7 0xef7b32899befaaa5d730c) (l 8 0xef7b32da265abefaaa5d730c)) (n 44 (n 54 (l 7 0xe2f699df7aaa5d730c041) (l 8 0xe2f899694dc4aaa5d730c041)) (n 54 (l 8 0xe6fe32699df7ec1aaa5d730c) (l 9 0xe6fe32899694dc4ec1aaa5d730c))))))) (n 49 (n 54 (l 8 0xbe9aa4e34cd95ceb2cecb71c) (n 11 (l 8 0xe34cefaa4a4465f5ceb2c71c) (l 9 0xe34cefaa4a44eec65f89c50e5d1))) (n 51 (n 11 (l 8 0xe6ce24a44d9f5ce71c69a041) (n 54 (l 8 0xe6ce245cea69ec171c69a30c) (n 59 (n 14 (l 7 0xe2489c691e797df30c104) (l 8 0xe2489c5d1694e797df30c104)) (n 14 (l 8 0xe6ce2489c691a447df30c041) (l 9 0xe6ce2489c5d1694a447df30c041))))) (n 11 (n 4 (n 56 (l 7 0xe6c7df65a5ceaaa71c041) (l 8 0xcace6faa47df65a5ce71c041)) (n 56 (l 8 0xe6caa9d9f65a5cedf771c041) (n 41 (l 8 0xe6cd9f65a5ced01df792471c) (l 9 0xcace6faa4d9f65a5ced01df771c)))) (n 41 (n 54 (l 8 0xe6ce246995ced01df771c30c) (n 25 (l 8 0xe6ce2450e5d1d01df771c30c) (n 52 (n 14 (l 7 0x89c691df7b2c9247df30c) (l 8 0x89c5d1694df7b2c9247df30c)) (n 14 (l 8 0xe6ce2489c691df77df30c041) (l 9 0xe6ce2489c5d1694df77df30c041))))) (n 54 (n 56 (l 8 0xe6c6995cedf7ec1aaa71c30c) (l 9 0xef7074b32e6faa46995ce71c30c)) (n 52 (n 25 (l 8 0xef7b32aa450e5d1bef71c30c) (n 14 (l 8 0xef7b32aa489c691bef7df30c) (l 9 0xef7b32aa489c5d1694bef7df30c))) (n 25 (n 44 (l 8 0xe2f92a50e5d1dc471c30c041) (l 9 0xe6fe3292a50e5d1dc4ec171c30c)) (n 44 (n 14 (l 8 0xe2f92a89c691dc47df30c041) (l 9 0xe2f92a89c5d1694dc47df30c041)) (n 56 (n 14 (l 8 0x89c691dc4ec1e79aaa7df30c) (l 9 0x89c5d1694dc4ec1e79aaa7df30c)) (n 14 (l 9 0xe6faa489c691dc4ec1cb27df30c) (l 10 0xe6faa489c5d1694dc4ec1cb27df30c))))))))))))))))

private theorem c25 : P 855567606987511954 11 := chk_P d25 855567606987511954 11 (by decide +kernel)

private def d27 : Cert :=
  n 27 (n 34 (n 48 (l 6 0xdf3a65614d7559630c) (l 8 0xdf3e16b69ab550e95160130c)) (n 42 (n 20 (l 7 0x951df730c8c1e38b6d659) (l 8 0xdad4682ccdf78c161994ee38)) (n 17 (l 8 0xdf3e16b6965806650e8ccd75) (n 20 (l 8 0xe30b56a65981df7cd98ccd75) (n 45 (l 8 0xde306661994e30be38d75a28) (n 1 (l 7 0xdb5a68df7cd9e1694e30b) (l 9 0xdb5cf3de3a68c0e966658e1630b))))))) (n 35 (n 17 (l 8 0xe32ced59c658126ab550eefb) (n 20 (l 8 0xe32d6ac2d725cd9597984efb) (n 22 (l 8 0xd75d84619cf29a53b0ecba28) (n 48 (l 8 0xd75d849a5cb2cd9617ecba28) (n 24 (l 7 0xe32ceddb5aa694eecba28) (l 9 0xe32d6a984dad95ccd9397ecba28)))))) (n 48 (n 4 (n 11 (l 6 0xcf2a2892565a597d75) (n 25 (l 7 0x9645d6a14efbd75cb230c) (l 8 0xcf2964a2251a597efbd7530c))) (n 20 (l 8 0xef7a72cd98a69645d6d7530c) (n 34 (l 8 0xefbdf3ca99646965d8d7530c) (n 41 (l 8 0x69a6585d6cf7db530b9a6924) (l 9 0x69a6585d6ef7db5cf2a249662cc))))) (n 22 (n 4 (l 8 0xa2495150e899cf22ccec1d75) (n 11 (l 7 0xdb5df3ca9658066a2494e) (n 37 (l 7 0x899a14601ef7db5cf230c) (n 40 (l 7 0xef7db5cf265806638e30c) (n 54 (l 8 0xefbdf3ca965806692438e30c) (n 1 (l 8 0xdf3ca966250ed7592445130c) (n 25 (l 8 0xef7a7250ed759a692445130c) (n 20 (l 8 0xefbdf3ca99a2d7592445130c) (n 41 (l 8 0xdf39a2d7592461845138e30c) (l 9 0xef7cf29a2d7592461845138e30c)))))))))) (n 37 (n 20 (l 8 0xe32d6aced662dc4ec15d730c) (n 51 (l 8 0xa22d75d84ec16172cce3869a) (l 9 0xe32dc4dadd6a8a865aec16172cc))) (n 54 (n 24 (l 8 0xdf3ee9cb8a24aa62cc69a38e) (n 41 (l 7 0xdf3e2465a5ce30b98171c) (l 9 0xef7cea981cb892865a5ce2cc71c))) (n 24 (n 40 (l 8 0xef7e32cedd75aa62cc69a38e) (n 42 (l 8 0xef7e326918a22ccb6d7df38e) (n 11 (n 45 (l 7 0xe32df7d759a67df69a38e) (l 8 0xdf3ca9e24d759a67df69a38e)) (n 41 (l 8 0xdf3e249a2691d757df38e30c) (n 51 (l 8 0xe249a2691efbd757df38e30c) (l 9 0xef7e3292d9a2691d757df38e30c)))))) (n 40 (n 51 (l 8 0x5ce30bec1984e38d7571c69a) (n 38 (l 8 0xef7e326995ce2ccd75b6d71c) (l 9 0xe32d6a6995ce30bdc4ec1b6d71c))) (n 11 (n 42 (l 8 0xe327df65a5cedc4b6d71c041) (n 51 (l 8 0xe245cea44981d757df71c69a) (n 4 (l 8 0xe3292d7df65a5ced7571c041) (n 25 (l 8 0xe38ca9b645ce981df7d7571c) (n 36 (l 8 0xca95ce981df7d757df71c69a) (l 9 0xe32a6d5ce981df7d757df71c69a)))))) (n 41 (n 25 (l 8 0xe2450e5d1981df7d7571c30c) (n 14 (l 8 0xdf3e2489c691981d757df30c) (l 9 0xdf3e2489c5d1694981d757df30c))) (n 51 (n 38 (n 14 (l 7 0xe24691efbd757df71c30c) (l 8 0xe245d1694efbd757df71c30c)) (n 14 (l 8 0xe2489c691ec1d757df30c104) (l 9 0xe2489c5d1694ec1d757df30c104))) (n 38 (n 26 (l 8 0xef7e3292d5ced757df71c30c) (l 9 0xef7e3292d7d950e5d1d7571c30c)) (n 25 (l 9 0xe32d6a92d50e5d1dc4ec171c30c) (n 36 (n 14 (l 8 0x89c691dc4ec1d75cb27df30c) (l 9 0x89c5d1694dc4ec1d75cb27df30c)) (n 14 (l 9 0xe32d6a89c691dc4ec1b6d7df30c) (l 10 0xe32d6a89c5d1694dc4ec1b6d7df30c)))))))))))))))

private theorem c27 : P 715271332032567314 11 := chk_P d27 715271332032567314 11 (by decide +kernel)

private def d29 : Cert :=
  n 36 (n 11 (n 49 (l 7 0xd33db67d6c0ea699a64d3) (l 8 0xdf3d35ca9d9f59ac0e9a64d3)) (n 49 (n 54 (l 7 0xd33ee9c0e9a65964d31c7) (l 8 0xd33ee99a27d6e8ec114d31c7)) (n 54 (n 50 (l 7 0xef7696c0ed349a64d330c) (l 8 0xd33ee9696c0edc79a64d330c)) (n 55 (l 8 0xd74ca99a27d6691c0e4d330c) (n 48 (n 50 (l 7 0xd749a2696efbeba4d330c) (l 8 0xd33ee99a2696d47eba4d330c)) (n 50 (l 8 0xd749a27d6691e8eefb4d330c) (l 9 0xd33ee99a27d6691e8ed474d330c))))))) (n 42 (n 11 (l 8 0xdb6b71a1fde369be34c9094e) (n 49 (l 8 0xe34efb6df8e241194ed821c7) (n 17 (l 8 0xef7e341ed6df8a28ccc8238e) (n 31 (l 8 0xef7e341ed40cc828a269a38e) (l 9 0xef78da6f240c1edd82e348a894e))))) (n 50 (n 17 (l 8 0xef7d749a2b6d59fe8e8cc4d3) (n 31 (l 8 0xef7d749a2e8e2ccb6d69a4d3) (n 34 (l 8 0xefbdfad74c2d3a559a4d330c) (n 58 (l 8 0xd74c2d9a559a8ccefba284d3) (n 35 (l 8 0xdb6d74c0e966b56ecba284d3) (l 9 0xef7d74dadc0e96659a2cca284d3)))))) (n 11 (n 31 (l 8 0xdf3d35b69c5ae139a641038e) (n 45 (l 8 0xd74de369be139a694ea28410) (n 26 (l 8 0xdf7cf4d76a68c0e966e13410) (n 56 (l 8 0xdb5c68a63df39a694e6db410) (n 37 (l 8 0xdb5d33c68de3590c306db4d3) (n 49 (l 8 0xd33a63590c0edb69a66db4d3) (l 9 0xdb5d33de3a68590c0e9a66db4d3))))))) (n 31 (n 49 (l 8 0xd33ee99a2e13411e8e1c7082) (n 55 (l 8 0xd74b699a2e1369140c38e082) (n 16 (l 8 0xd33d47b699a2e13e8e69a082) (n 45 (l 8 0xd749a2e13691e8eefb30c082) (l 9 0xd33ee99a2e13691e8ed4730c082))))) (n 45 (n 17 (l 8 0xd749a2df7edbe13e8e8cc082) (n 35 (l 8 0xd74e8e966e136dbed0a28082) (l 9 0xef7d74e8e9668a86dae1340c082))) (n 17 (n 55 (l 8 0xd749a2e13582a696db38e30c) (l 9 0xd33c4c8e98a6edbe13e8ed47582)) (n 55 (l 9 0xa689668b6d743b009669be1340c) (n 56 (n 34 (l 8 0xc7169b310ee994ed47cf3082) (n 41 (l 8 0xc7169b310d47d82cf39a638e) (l 9 0xedb6a340cc689a694ed47d82cf3))) (n 26 (n 54 (l 8 0xd33efba68c0e96640c4d31c7) (l 9 0xa229a5a7b3bad3340cd47c024d3)) (n 34 (l 9 0xd33e8ec02590331969edbd474d3) (n 41 (n 53 (l 8 0xeba3b009640ccf39a66db4d3) (n 2 (l 8 0xd33c71310e8e9a66db4d31c7) (l 9 0xeb6d333b0c4c4169a66db4d31c7))) (n 53 (l 9 0xe8e966c02590323edbcf3a284d3) (n 2 (l 9 0xd33c68e8e9668e3310edb4d31c7) (l 10 0xeb6d333b0c68966323edb4164d31c7))))))))))))))

private theorem c29 : P 1008568257437456516 11 := chk_P d29 1008568257437456516 11 (by decide +kernel)

private def d31 : Cert :=
  n 42 (n 11 (l 8 0xdf1a2c8c1d38b7665094e79e) (n 34 (l 8 0x50e95140cc771c1d38b6c082) (n 49 (l 8 0x96545050ee34b23d8264779e) (n 7 (l 8 0x96545050ea2c8cce34d8279e) (n 16 (l 8 0xe38d018f7b6db2894ed8279e) (n 35 (l 7 0xa2846550ee34dad09979e) (n 54 (l 8 0xb2894ee38d01df779e65930c) (n 40 (l 8 0x94e642e38d01df7b6d79e30c) (l 9 0xb6c50e951642e38d01df779e30c))))))))) (n 45 (n 11 (l 8 0xd74de3066e1365094ea2879e) (n 25 (n 1 (n 14 (l 6 0xa11e38df7d7579e30c) (l 7 0x951a14e38df7d7579e30c)) (l 8 0xe38d35a1150e966df78cc79e)) (n 20 (l 8 0xe38eb7d3506689e9518cc082) (n 34 (l 8 0xe13df7e8e95140cd75d01082) (n 1 (l 8 0xeb73a5468e1340cd7579e082) (l 9 0xd74de3310468e8e966e1379e082)))))) (n 11 (n 1 (n 25 (l 7 0xdb6d6ca29e1694edf779e) (l 8 0xdf3db6d6ca29e1359094e79e)) (n 44 (n 56 (l 7 0xcf3df1650a6994edb679e) (l 8 0xd33df1c0e969590653db679e)) (n 56 (l 8 0xdb5c68a63df36509a694e79e) (n 25 (n 37 (l 7 0xdb6d74c68de3c3079e596) (n 49 (l 7 0xa63c0edb6d349a679e596) (l 8 0xdb6d74de3a68c0e9a679e596))) (n 37 (l 8 0xdb5d33c68de3590c3079e4d3) (n 49 (l 8 0xd33a63590c0edb69a679e4d3) (l 9 0xdb5d33de3a68590c0e9a679e4d3))))))) (n 25 (n 1 (n 40 (l 6 0xdb5e1694edf779e30c) (l 8 0xd6cd9150e969e16df779e30c)) (n 40 (l 8 0xdb6d74c0e966e16df78cc79e) (n 35 (l 8 0xdb647050ed34d71966e1679e) (n 37 (l 8 0xd34d6cc30e16d94df7c4c79e) (n 53 (l 8 0xe1650ec11df7a699a679e30c) (n 48 (l 8 0xb26d94df7c4cd34a6979e596) (l 9 0xb26d34e16d9150edf7c4ca6979e))))))) (n 1 (n 54 (l 8 0xdf3b2ca29596e1394e40c79e) (n 40 (l 8 0xebadf33a5e1340c582d7579e) (n 16 (l 7 0xdf3d6ce8e96989ee13082) (n 14 (l 8 0xdf3d6c89ee13582a6945130c) (l 9 0xeb8df3d6c89e4d4a6995158230c))))) (n 40 (n 56 (l 8 0xd47cf3de33109a694ed8279e) (n 55 (l 8 0xdb6d74c0e96609640c79e4d3) (n 2 (l 8 0xd33e8e9668e3310d4779e4d3) (l 9 0xeb6d333b09668cc416d4779e4d3)))) (n 54 (n 35 (l 8 0xd33c0e966e13590c7179e1c7) (l 9 0xd33b26c0e969c4c416e13dc779e)) (n 35 (n 56 (l 8 0x45050e966c71d47cf379e082) (n 14 (l 8 0xd33450c71d475829a679e4d3) (n 16 (l 8 0xd339a5c71d47c02eba79e4d3) (l 9 0xd33c11966096513c71d47eba79e)))) (n 56 (l 9 0xd47df3b26c4c41150e96989e082) (n 14 (n 53 (l 8 0xdf39a689e45140c582a694d3) (l 9 0xd33b2689ec4c411dc7582a694d3)) (n 16 (l 9 0xd33c71d47dfab2696989ec024d3) (l 10 0xd33d47dfab26c1196989e096513c4c)))))))))))

private theorem c31 : P 430999127453292678 11 := chk_P d31 430999127453292678 11 (by decide +kernel)

private def d33 : Cert :=
  n 7 (n 17 (l 8 0xeec8e279f331e2f50ed04082) (n 20 (n 35 (l 7 0xe2feded04c719655d7082) (l 8 0xe2feec95f7a2c4cd045d7082)) (n 31 (l 8 0xe2feec40cc5a5ced048a2082) (n 34 (l 8 0xe2feec40cc5a965397d04082) (n 12 (l 8 0xe2fefbb2879a965397d04d82) (l 9 0xe2fc68b2369e965397ed0d04d82)))))) (n 17 (n 35 (l 8 0xefb7b2e2fc6d09950ed0471c) (n 49 (l 7 0xe2feec79f89c50ed04642) (n 30 (l 8 0xe2fb6c50edc4642d0171c30c) (n 25 (n 44 (l 6 0xe2f50edc4d0171c30c) (n 52 (l 7 0xef750ecb2befb6d71c30c) (l 8 0xcb2e2f50edc4ec1b6d71c30c))) (n 44 (l 8 0xe2f89c50edc4d017df30c082) (n 52 (l 8 0xef789c50ec82befb6d7df30c) (l 9 0xe2f89c50edc4c82ec1b6d7df30c))))))) (n 34 (n 49 (l 7 0xe2feec95f414397d04082) (n 16 (l 8 0xe2fb6c95f397dc4d0169a082) (n 14 (n 44 (l 7 0xe2fdc4d017df69a30c082) (n 52 (l 7 0xef7c82befb6d7df69a30c) (l 8 0xe2fdc4c82ec1b6d7df69a30c))) (n 44 (l 8 0xe2f95f694dc4d015d730c082) (n 52 (l 8 0xef795f694c82befb6d5d730c) (l 9 0xe2f95f694dc4c82ec1b6d5d730c)))))) (n 49 (n 31 (l 7 0xe2feec414397d042c271c) (l 9 0xd9441908b134e2fb23ede95c397)) (n 20 (n 35 (l 8 0xefb7b2e2f95c099d04b6d5d7) (n 50 (n 1 (l 7 0x95c7d9dc4befb6d5d730c) (l 8 0xef713495c7d9befb6d5d730c)) (n 59 (l 8 0xe2f7df95cd04642b6d5d730c) (l 9 0xe2fb6c7de95cdc4642d015d730c)))) (n 31 (n 59 (l 8 0xe2f5ced04c82b6d71c69a30c) (n 50 (l 8 0x5ce30bdc4d01befb6d71c69a) (l 9 0xe2fb6c5ce40cdc42c2d0171c69a))) (n 59 (l 9 0xe2fd04c82dad95c65a3978cca28) (n 35 (l 9 0xe2fd04dadc9e95c41939708ba28) (n 50 (l 9 0xdc4dad95c69939730bd01befa28) (n 2 (l 9 0xe2fb6db2895c79a39740cdc4d01) (l 10 0xe2fdc4dadb2895c79a39765030bd01))))))))))

private theorem c33 : P 708948797494089878 11 := chk_P d33 708948797494089878 11 (by decide +kernel)

private def d35 : Cert :=
  n 41 (n 48 (l 8 0xdf130b536d74b2691e5d6861) (n 49 (l 8 0xd9439744bb26d34e2191e59c) (n 56 (n 11 (l 7 0xdb6d6c5ce981df779e71c) (n 54 (l 7 0x5ceb2c981df779e71c30c) (l 8 0xd6c50e5d1981df779e71c30c))) (n 11 (l 8 0xd019acd7691e7165cedf7861) (n 23 (n 53 (l 7 0x91e981df786171c51430c) (l 8 0xd019ac91ed94df786171c30c)) (n 53 (l 8 0x91e71650e981df786145130c) (l 9 0xd019ac91e716d9150edf786130c))))))) (n 44 (n 56 (l 8 0xdb645750e13795c2ccc4179e) (n 17 (l 8 0x91e71650edc4d01c4cbef861) (n 14 (l 8 0xdf107413691e71630bbef861) (n 1 (l 8 0x91e86195c597dc4d942ccbef) (l 9 0xdf130b536134c1c96191e597bef))))) (n 49 (n 37 (l 8 0xdb6134c30e2f50bede5978e3) (n 56 (l 7 0xd9439744b126ede8e371c) (n 17 (l 7 0xd049afede92371650e861) (n 4 (l 8 0xc307165ce50bede923bef861) (n 14 (l 8 0xbe68e391e716ecbdb6d34861) (l 9 0xbe6db650bede923c1c597d34861)))))) (n 56 (n 17 (l 8 0xdc4981ede50e8ccd75b6d71c) (n 20 (l 8 0xdc4981ede95c8ccd75b6d5d7) (n 59 (l 7 0xd75dad12695c3978cca28) (n 4 (l 8 0x95c39730b8c1d75b6da2879e) (l 9 0xd75dadde306695c39730ba2879e))))) (n 17 (n 1 (l 8 0xd6fc9e92d59c50edc486130c) (n 4 (l 8 0xefb7b2d6f92d59c50e8cc861) (l 9 0xef7d747b292dbe659c50e8cc861))) (n 1 (n 20 (l 8 0xd6fc9e92d86195c597dc430c) (l 9 0xd6fdc4dadc9e92859c5ce96130b)) (n 36 (n 4 (l 8 0xd6fc1c597394efb2cccb2861) (n 11 (n 53 (l 7 0xc307165cedf7cb29a6861) (n 14 (l 7 0xbe6716df7db6d34cb2861) (l 8 0xbe6c1c597df7db6d34cb2861))) (n 14 (l 8 0xef7db6d74be6716cb286130c) (l 9 0xef7d74be6c1c597d94cb286130c)))) (n 4 (l 9 0xc2d7165ced6fc9eecb528323961) (n 14 (n 53 (n 59 (l 7 0xb6d59c8cccb2a289a6861) (l 8 0xde3c9eb6d59c30ba289a6861)) (n 59 (l 8 0xdadbe659c8ccd34cb2a28861) (l 9 0xdadbe6de3c9e59c30bd34a28861))) (n 11 (l 9 0xd74dadbe6de3c1c961c9e597a28) (l 10 0xef7d747b2dad528be6c1c9615978cc))))))))))

private theorem c35 : P 718240003512227858 11 := chk_P d35 718240003512227858 11 (by decide +kernel)

private def d36 : Cert :=
  n 35 (n 56 (n 17 (l 7 0xd71b73ede1dc50e984082) (n 20 (l 8 0xc71d47b73725ede9845d7082) (n 7 (l 8 0xc6896539779eed0984d82cf3) (l 9 0xdb5b73c6812695c39708b79eed0)))) (n 17 (n 50 (n 28 (l 7 0xd34d6f98450eefbb6d861) (l 8 0xd34d6f984b56e8e513efb861)) (n 28 (l 8 0xd74cefc6d984ede50e861082) (n 45 (l 8 0xd34d6f984edee8e513861082) (n 53 (l 7 0xedee8e513984582cf3861) (n 4 (l 8 0xcefedee8e513582c718611c7) (l 9 0xd33be6edee8e513582c718611c7)))))) (n 20 (n 28 (l 8 0xd74cefc6d984edec828615d7) (n 45 (l 8 0xd34d6f984961edec82eba5d7) (n 50 (l 8 0xd34d6f9849615d6efbebac30) (n 53 (l 7 0x961edec02597984ebacf3) (n 38 (l 8 0xd33edec02597ebac718611c7) (l 9 0xcef961edec02597d04ebac711c7)))))) (n 28 (n 50 (l 8 0xd34d6f984dad5ceecba28861) (n 53 (l 8 0xced79eed05ce9842c2a28861) (n 4 (l 8 0xbefcedc6879eed05ce2c2861) (l 9 0xdadcf4c68be608b79eed05ce861)))) (n 45 (n 11 (n 37 (l 6 0xd6f5d379ec90d04a28) (n 4 (l 7 0xd6f79ec904d35cea28861) (l 8 0xd74be679ec904d35cea28861))) (n 14 (n 50 (l 7 0xd34d6f984efba288614d3) (n 4 (l 7 0xd6f79eed0a288614d3082) (l 8 0xd74be679eed0a288614d3082))) (n 38 (l 8 0xd745d379eed0c82ebaa28861) (l 9 0xd6f9615d379eed0d04c82ebaa28)))) (n 50 (n 14 (l 8 0xdb5d04be6ecba288615964d3) (n 4 (l 8 0xefb2fad6f9615965d3c30a28) (l 9 0xecbeb6d74be69615965d3c30a28))) (n 53 (n 14 (l 8 0x59008bede984cf3a288614d3) (l 9 0xe8b0b0961590ede5d3984cf3a28)) (n 2 (n 14 (n 4 (l 7 0xcefc6879eed08614d31c7) (l 8 0xd33c68be679eed08614d31c7)) (n 38 (l 8 0xd33c685d379eed0eba8611c7) (l 9 0xcefc689615d379eed0d04eba1c7))) (n 14 (l 9 0xd33be6136c68ede4162c78614d3) (n 4 (l 9 0xcefc68961ede4165d3eba2c7c30) (l 10 0xeb6d33c68be6961ede4165d32c7c30))))))))))) (n 45 (n 11 (n 37 (l 8 0xe38bf579a4d7c90dc4d01a28) (n 56 (l 8 0xa1f79a5cedc4981d7571c410) (n 4 (l 8 0xd6fa1f79a713c905ce861041) (n 30 (n 1 (l 7 0xd6f7135cedf7a28861410) (l 8 0xd74be67135cedf7a28861410)) (n 1 (l 8 0xd6fa1f713c905cedf786169a) (l 9 0xd74be6a1f713c905cedf786169a)))))) (n 37 (n 56 (n 59 (l 7 0xa2251ad755d730c104082) (n 20 (l 7 0x89edc4d755d730c082041) (l 8 0xa2279a40cdc4d755d7082041))) (n 16 (l 8 0xd6fa2279a5d3ebadc4d01082) (n 30 (l 8 0xd6fa144d7ebadc4d0130c082) (l 9 0xec1d04dfad6fa2251a4d7c8230c)))) (n 56 (n 16 (l 8 0xa1f89c79a5cedc4981d75082) (n 30 (n 4 (n 14 (l 6 0xa11d7571c30c082041) (l 7 0x5d1a14d7571c30c082041)) (n 14 (l 7 0xa11981df7d7571c30c082) (l 8 0x5d1a14981df7d7571c30c082))) (n 40 (n 1 (l 7 0x5cedc4d7571c69a30c082) (l 8 0xef71265ced7571c69a30c082)) (n 38 (n 14 (l 7 0xef7691d757df71c30c082) (l 8 0xef75d1694d757df71c30c082)) (n 14 (l 8 0x89c691dc4ec1d757df30c082) (l 9 0x89c5d1694dc4ec1d757df30c082)))))) (n 16 (n 34 (l 8 0xd6fe8e5d3dc4d017df69a082) (n 4 (n 14 (l 7 0xd6fa1f79a713861082041) (l 8 0xd6fa1fe9c79a4d7861082041)) (n 58 (l 8 0xd34d6f981a1f79a5d3861082) (n 1 (l 8 0xd6fa1f79a7135cedf7861082) (l 9 0xd74be6a1f79a7135cedf7861082))))) (n 30 (n 4 (n 14 (l 7 0xd6f713a1186130c082041) (n 19 (l 7 0xd6fa11eba86130c082041) (l 8 0xd6fe9c5d1a1486130c082041))) (n 14 (n 1 (l 7 0xd6f713a11df786130c082) (l 8 0xd74be6713a11df786130c082)) (n 19 (l 8 0xd34d6f981eb7a1186130c082) (n 1 (l 8 0xd6fdf7e9c5d1a1486130c082) (l 9 0xd74be6df7e9c5d1a1486130c082))))) (n 20 (n 38 (l 8 0xef7d74e9c5d1c828617df30c) (n 52 (l 8 0xef7e9c8a15d1c82bef7df30c) (l 9 0xd6fe9c8a15d1dc4c82ec17df30c))) (n 34 (n 23 (l 8 0xec1d04dfad6fc827df69a30c) (n 52 (l 8 0xef7691e8ec82bef7df4d330c) (l 9 0xd6f691e8edc4c82ec17df4d330c))) (n 1 (n 17 (l 8 0xd6f713e8edc4c828617df30c) (n 58 (l 8 0xd6fa1f5d3c8286169a30c104) (l 9 0xd6fa1f7135cedc4c8286169a30c))) (n 4 (n 17 (l 8 0xd6f713e8ec82efb8617df30c) (n 14 (l 8 0xd6fa1f713c82efb86169a30c) (l 9 0xd6fa1fe9c4d7c82efb86169a30c))) (n 17 (l 9 0xef7d74be6713e8ec828617df30c) (n 58 (l 9 0xd74be6a1f5d3c82efb86169a30c) (l 10 0xef7d74be6a1f7135cec8286169a30c)))))))))))) (n 50 (n 17 (n 28 (n 1 (l 7 0xd6f50edc49248617df30c) (n 4 (l 7 0xd6f50eefb9248617df30c) (l 8 0xef7d74be650e9248617df30c))) (n 38 (l 8 0xef7d747d6e8e51392486130c) (n 52 (l 8 0xef78a17d6e8e513bef92430c) (l 9 0xd6f8a17d6e8e513dc4ec192430c)))) (n 20 (n 28 (n 1 (l 7 0xd6fdc49248617df5d730c) (n 4 (l 7 0xd6fefb9248617df5d730c) (l 8 0xef7d74be69248617df5d730c))) (n 38 (l 8 0xefbdfad74c1f59792486130c) (l 9 0xec1d04dfad6fc1f96486259730c))) (n 28 (n 4 (l 8 0xd6f924a1f5ce30bec186169a) (n 1 (l 8 0xd6fd9fa245ce30bdf786169a) (l 9 0xef7d74be6d9fa245ce2cc86169a))) (n 31 (n 11 (n 4 (l 7 0xd6f4d35ce92486169a041) (n 1 (l 7 0xd6f4d35cedf792486169a) (l 8 0xd74be64d35cedf792486169a))) (n 38 (l 8 0xef7d74e8e5d392486169a30c) (n 52 (l 8 0xef78a1e8e5d3bef92469a30c) (l 9 0xd6f8a1e8e5d3dc4ec192469a30c)))) (n 34 (l 9 0xef7e8ec01d04d6f9646965d330c) (n 1 (l 9 0xdf7136d6fa24e8e9616965d32cc) (n 4 (l 9 0xeba3b0d6fa249616965d3efb2cc) (l 10 0xef7eb6d743b0be6a249616965d32cc)))))))) (n 11 (n 37 (n 49 (l 8 0xdb6134cefe304d7590b2c79e) (l 9 0xe34d6fcf7136c01b2879a4d7590)) (n 56 (n 49 (l 8 0xb26db61297de5cecf371c410) (n 4 (l 8 0xd6ca1f79a5cecf371c410041) (l 9 0xdf3d6cd9fa2979a5ce98171c410))) (n 4 (n 22 (l 8 0xd75bf3b2891ec41c0e8614d3) (n 40 (l 8 0xd75bf379a7135cec01861410) (l 9 0x7135cec1f79ac41cefd6c910861))) (n 22 (n 53 (l 7 0xdf3a6891e981c0e8614d3) (n 1 (l 8 0xdf3be9a2c91edb68614d338e) (n 40 (l 8 0xdf7cf4be6c0edb686179e4d3) (l 9 0xd33df1b26be991ec0edb68614d3)))) (n 40 (n 1 (l 8 0xdf7cefd7679a7135ce861410) (n 47 (n 14 (l 7 0x79a713df7db6d34861410) (l 8 0xc1c79a4d7df7db6d34861410)) (n 14 (l 8 0xdf7cf4d7679a7139a6861410) (l 9 0xdf7cf4d76c1c79a4d79a6861410)))) (n 53 (l 9 0xdf37135ce981c1f79a910a69861) (n 1 (l 9 0xdf3be9d9f79a7139105ceb2c861) (n 30 (n 47 (n 14 (l 7 0xdf1713db6d34b2c861410) (l 8 0xdf1c1c4d7db6d34b2c861410)) (n 14 (l 8 0xd33df1b26713db6a69861410) (l 9 0xd33df1b26c1c4d7db6a69861410))) (n 47 (n 48 (l 8 0xdf7c5a5d3910db6d34b2c861) (l 9 0xd9fdf7c5a7139105ced34b2c861)) (n 48 (l 9 0xdf7cf4b26c5a5d3910db6a69861) (l 10 0xdf7cf4b26d9fc5a7139105cea69861))))))))))) (n 37 (n 49 (n 56 (l 8 0xeec7a2414104d82cf35d71c7) (n 54 (l 8 0xd34cefb2cede4165d3c301c7) (n 16 (l 8 0xcef89e5d3d04c02ebab2c1c7) (l 9 0xcefeec7a2c025974d4d04eba1c7)))) (n 54 (l 9 0xe34cefc01ede6965d3dc7b2840c) (n 56 (n 59 (l 8 0xa2251ad47cf35d730c104082) (n 7 (l 8 0x89e694a2c40ccf35d7104082) (n 20 (l 8 0xd6c89ecf3dc45d730c082041) (l 9 0xd6ca2279a40ccf3dc45d7082041)))) (n 55 (l 9 0x69a5975130b00747a2a2cd6f40c) (n 1 (n 20 (l 8 0xcefd6c89e5d7582eba30c104) (l 9 0xcefd6ca2279a5d340c582eba104)) (n 16 (l 9 0xcefb2ca2279a5d3d47d04c02eba) (n 53 (n 20 (l 8 0xefb7a2c02597ebacf330c104) (l 9 0xede6960b08a85d3ebacf330c104)) (n 20 (l 9 0xcefeec7a2c02597d04eba30c1c7) (n 22 (n 30 (l 8 0xcefb28d04ebac304d330c1c7) (l 9 0xcefeeca22d04ebac304d330c1c7)) (l 10 0xcefeeca2279a5d3d04c02eba30c1c7)))))))))) (n 40 (n 56 (l 9 0xec1984df3d751dc79a5ce40cd82) (n 1 (n 22 (l 8 0xdf3bf5d84e8e86179e4d330c) (n 54 (l 7 0xdf7cef79a7135ce40c861) (n 55 (l 7 0xd6f79a7135ce40c861082) (n 14 (l 8 0xd75bf379a71340c861104082) (l 9 0xd75bf3e9c79a4d740c861104082))))) (n 22 (n 55 (l 8 0xdb6d74be6c0e86179e4d330c) (n 53 (l 8 0xeba3b0ede984cf38614d330c) (n 4 (l 8 0xeba3b0cefede8614d330c1c7) (l 9 0xeb6d333b0be6ede8614d330c1c7)))) (n 55 (l 9 0xc307135ce0b6d74be679a40c861) (n 28 (l 9 0xd74cef984efb79a5ce40cd82861) (n 53 (l 9 0xefb79ae8e5d340c984c02cf3861) (n 4 (l 9 0xcefefb79ae8e5d340cc028611c7) (n 14 (l 9 0xd33be6efb79a40cd828614d31c7) (l 10 0xeb6d330b0be6efb79a5d340c8611c7))))))))) (n 54 (n 56 (l 8 0xdf3c419ac69e310ee91dc5ce) (n 1 (l 9 0xdf3be991e6967135ce40cb2c861) (n 59 (l 9 0xd33be6696c0e5d3c4c707924861) (n 22 (l 9 0xd33b26be991ec0ec4cdc78614d3) (n 28 (l 9 0x92479a40cc77cf4b26be95ce861) (l 10 0xc5a7a440cd33b26be9c0e5d3dc7861)))))) (n 56 (n 59 (n 26 (l 8 0xd477225ce984cf37df30c082) (l 9 0xd4772250e5d1c4c984cf37df082)) (n 49 (n 34 (n 14 (l 7 0x450a44cf3b2c7df1c7082) (l 8 0x5d1414a44cf3b2c7df1c7082)) (l 9 0x5d745050eb261297de707cf3082)) (n 7 (n 16 (l 8 0xa44b2c9a27df79a5cecf3082) (n 26 (l 8 0xa44b2c9a25cecf37df30c082) (l 9 0xa44b2c9a279f50e5d1cf330c082))) (n 38 (n 16 (l 8 0xdf37df79a5ced75a6971c082) (n 26 (l 8 0xdf35ced75a697df71c30c082) (l 9 0xdf37de50e5d1d75a6971c30c082))) (n 16 (l 9 0xdf3d6c12989c7df79a5ce082041) (n 26 (l 9 0xdf3d6c12989c5ce7df30c082041) (l 10 0xdf3d6c1297de89c50e5d130c082041))))))) (n 1 (n 22 (n 47 (l 8 0x91e8a1e8e513dc4b2c45130c) (l 9 0xdf3d6c12991e8a1e8e51345130c)) (n 16 (n 28 (n 47 (l 7 0x7df79a5cedc4b2c861082) (l 8 0xdf3d6c1297df79a5ce861082)) (n 30 (l 8 0xdf7cefa44d6ce8e5d3861082) (n 47 (l 8 0x8a1e8e5d3dc4b2c7df69a082) (l 9 0xdf3d6c1298a1e8e5d37df69a082)))) (n 30 (n 14 (n 47 (l 7 0x713dc4b2c86145130c082) (l 8 0xdf3d6c12971386145130c082)) (n 19 (l 8 0xcefa44dfad6c86145130c082) (n 47 (l 8 0xe9c5d1dc4b2c86151430c082) (l 9 0xdf3d6c129e9c5d186151430c082)))) (n 14 (n 47 (l 8 0x8a1713691dc4902b2c7df30c) (l 9 0xdf3d6c1298a17136919027df30c)) (n 19 (l 9 0xcefa44dfad6c8a16919027df30c) (n 47 (l 9 0xe9c8a15d1694dc4902b2c7df30c) (l 10 0xdf3d6c129e9c8a15d16949027df30c))))))) (n 16 (n 28 (n 4 (l 7 0xcefd6cc5a79f5ce861082) (l 9 0xdf3d35b26be9c5a79f5ce861082)) (n 53 (l 9 0xdf3a691268a17df79ae8e5d3c02) (n 55 (l 9 0xb26be98a17df79a4d35cec02d34) (n 38 (l 9 0xd33c5a79fe8e5d3c02a698611c7) (n 14 (n 30 (n 4 (l 7 0xcefc71b2c8614d31c7082) (l 8 0xd33be9c71b2c8614d31c7082)) (n 4 (l 8 0xcef8a1c5ab2c7df4d31c7082) (l 9 0xd33be98a1c5ab2c7df4d31c7082))) (n 30 (n 4 (l 8 0xcef5d3c02ebac71b2c8611c7) (l 9 0xd33be95d3c02ebac71b2c8611c7)) (n 4 (l 9 0xcef8a1c5a5d37dfc02ebab2c1c7) (l 10 0xd33be98a1c5a5d37dfc02ebab2c1c7)))))))) (n 28 (n 4 (n 26 (l 8 0xefbb35bf35ce9028617df30c) (l 9 0xefbb35bf379f50e5d1c4c902861)) (n 26 (n 47 (l 8 0xdf7eec5ce902d348617df30c) (l 9 0xdf3d35ee9b265ce9028617df30c)) (n 47 (l 9 0xdf7eec79f50e5d1c4c902d34861) (l 10 0xdf3d35ee9b2679f50e5d1c4c902861)))) (n 55 (n 22 (l 9 0xd74b26be991e8a14d350ec1130c) (n 30 (l 9 0xd74b26be94d350e5d1c0286130c) (l 10 0x6915d350ed74b26be98a1902c1f30c))) (n 26 (n 38 (l 9 0xd33ee9e8e902c1f5d3d4786130c) (n 53 (l 9 0x8a1e8e902c1f5d3efba44cf330c) (n 14 (n 41 (l 8 0xd338a1902b2c7df4d330c1c7) (l 9 0xcefeec8a1d049027df4d330c1c7)) (n 41 (l 9 0xd338a1902c1f5d3ebab2c30c1c7) (l 10 0xcefeec8a1902c1f5d3d04eba30c1c7))))) (n 53 (n 14 (n 30 (l 8 0xa69126582cf38614d345130c) (l 9 0xee91268a190259fcf34d345130c)) (n 30 (n 23 (l 8 0xa69126c02ebacf386151430c) (l 9 0xa69126513582c11ebacf386130c)) (n 2 (l 9 0xee91268a15135d1ebacf37df30c) (n 23 (l 9 0xee91268a1c1febacf392451430c) (l 10 0xee91268a17d6513c11ebacf392430c))))) (n 14 (n 30 (n 4 (l 8 0xcefc4c582b2c8614d34511c7) (l 9 0xd33b26be9c4c5828614d34511c7)) (n 38 (l 9 0xd33ee990259fc4c8614d34511c7) (n 41 (l 9 0xd338a190259fc4cb2c4d34511c7) (l 10 0xcefeec8a190259fc4cd044d34511c7)))) (n 30 (n 4 (n 23 (l 8 0xcefc4cc02ebab2c8615141c7) (l 9 0xcef513582c11c4cebab2c8611c7)) (n 23 (l 9 0xd33b26be9c4cc02eba8615141c7) (l 10 0xd33b26be9513582c11c4ceba8611c7))) (n 38 (n 2 (l 9 0xd33ee95135d1c4ceba8617df1c7) (n 23 (l 9 0xd33ee9c1fc4ceba9248615141c7) (l 10 0xd33ee97d6513c11c4ceba9248611c7))) (n 2 (n 41 (l 9 0xd338a15135d1c4cebab2c7df1c7) (l 10 0xcefeec8a15135d1c4cd04eba7df1c7)) (n 23 (n 41 (l 9 0xd338a1c1fc4cebab2c9245141c7) (l 10 0xcefeec8a1c1fc4cd04eba9245141c7)) (n 41 (l 10 0xd338a17d6513c11c4cebab2c9241c7) (l 11 0xcefeec8a17d6513c11c4cd04eba9241c7))))))))))))))))))))

private theorem c36 : P 1008722198872676502 12 := chk_P d36 1008722198872676502 12 (by decide +kernel)

private theorem c34 : P 1008722198906230934 12 :=
  P_step 1008722198906230934 25 11 718240003512227858 1008722198872676502 (by decide +kernel) (by decide +kernel) c35 c36

private theorem c32 : P 1008726596952742038 12 :=
  P_step 1008726596952742038 42 11 708948797494089878 1008722198906230934 (by decide +kernel) (by decide +kernel) c33 c34

private theorem c30 : P 1008726597086959766 12 :=
  P_step 1008726597086959766 27 11 430999127453292678 1008726596952742038 (by decide +kernel) (by decide +kernel) c31 c32

private theorem c28 : P 1008726597103736982 12 :=
  P_step 1008726597103736982 24 11 1008568257437456516 1008726597086959766 (by decide +kernel) (by decide +kernel) c29 c30

private theorem c26 : P 1152841785179592854 12 :=
  P_step 1152841785179592854 57 11 715271332032567314 1008726597103736982 (by decide +kernel) (by decide +kernel) c27 c28

private theorem c24 : P 1152842334935406742 12 :=
  P_step 1152842334935406742 39 11 855567606987511954 1152841785179592854 (by decide +kernel) (by decide +kernel) c25 c26

private theorem c22 : P 1152842334937503894 12 :=
  P_step 1152842334937503894 21 11 1116793745460250772 1152842334935406742 (by decide +kernel) (by decide +kernel) c23 c24

private def d39 : Cert :=
  n 48 (n 34 (n 23 (l 7 0xcefc5ab15d47eba965492) (l 8 0xcefba56a0c5db154d2d47eba)) (n 23 (n 44 (l 7 0xcef961c7169eeba2c7492) (l 8 0xe8b1f5bf3c686a3961795492)) (n 26 (l 8 0xe8b1f5bf3ae585da28b154d2) (n 44 (l 8 0xcefba5860c7175e4d2eba2c7) (n 29 (l 8 0xe8b1f5bf3ae5ba84d2820555) (n 47 (l 8 0xc689658607954d2eba2c78e3) (n 37 (l 8 0xe8b1f5c687954d2cf38e3820) (l 9 0xe8b1f5ba8c6b8607954d2cf38e3)))))))) (n 23 (n 34 (n 53 (l 7 0xeb8ced95f54169a492082) (n 45 (l 7 0xe2feaa95f54169a492082) (n 1 (n 42 (l 6 0xe2f95fb2c69a492082) (l 7 0xeb8bf395fb2c69a492082)) (n 42 (l 7 0xe2f95fc5ab154921c7082) (l 8 0xeb8bf395fc5ab154921c7082))))) (n 7 (n 31 (l 7 0xeb8bf3aa1c5ab15492082) (n 26 (n 33 (l 6 0xcefa28b15eba492082) (n 42 (l 6 0xe2fa28b15965492082) (l 7 0xeb8bf3a28b15965492082))) (n 33 (l 7 0xcefc68b2355eeba492082) (n 44 (n 42 (l 6 0xe2fc7196579e492082) (l 7 0xeb8bf3c7196579e492082)) (n 42 (l 7 0xe2fc687959658e3492082) (l 8 0xeb8bf3c687959658e3492082)))))) (n 44 (n 58 (l 7 0xcef86195f79ac41492082) (n 33 (l 7 0xcef7df79a2c2c4171c492) (l 8 0xe2fcea7df95c79a2c2c41492))) (n 49 (l 8 0xeb8bf3aa195c7e37952c2492) (n 31 (n 42 (l 7 0xe2f2c2541b6d71c69a492) (l 8 0xd6fcede21e9c2c254169a492)) (n 42 (n 1 (l 7 0xe2f95c79a2c2b6da28492) (l 8 0xe2f95c8da7952c2b6da28492)) (n 47 (n 1 (l 7 0xe9c96179a2c2b6da28492) (l 8 0xe9c9618da7952c2b6da28492)) (n 58 (n 1 (l 7 0xced96179ad75a28492082) (l 8 0xced9618da795d75a28492082)) (n 1 (l 8 0xcede2195c79a2c2d75a28492) (l 9 0xcede2195c8da7952c2d75a28492)))))))))) (n 34 (n 42 (n 49 (l 7 0xe2f9657e0b153920c7082) (n 3 (l 7 0xe2fb6c81f48e54175d082) (n 1 (l 7 0xe2fb6c95f81a39275d082) (l 8 0xe2f95f81ab15392b4775d082)))) (n 45 (n 14 (l 7 0xd6f81fe1368354175d082) (n 56 (n 3 (l 6 0x81f541d7575d492082) (l 7 0x95f81a541d7575d492082)) (n 3 (l 7 0xd6f81f4d2541eba75d082) (l 8 0xd6f95f81a4d2541eba75d082)))) (n 3 (n 47 (l 7 0x81fb2c541c5de8e493082) (n 49 (l 7 0xebae1348e81fb15bae082) (n 14 (l 7 0xd6c81fe13541bae75d082) (l 8 0xeb8d6c81f4d2541bae75d082)))) (n 47 (l 8 0xe8e95f81ac5db15493047082) (n 49 (n 14 (l 7 0x81fb15e13cf3bae1c7082) (l 8 0xeb8ba57e0b154d2cf31c7082)) (n 14 (n 1 (l 7 0xd6cb9a81fe13cf375d082) (l 8 0xb9a81fb15e13d47cf375d082)) (n 1 (n 19 (n 26 (l 6 0xd6c95febacf375d082) (l 7 0xd6cba57e0ebacf375d082)) (n 26 (l 7 0xeb8d6c95fcf375d492082) (l 8 0xeb8d6cba57e0cf375d492082))) (n 19 (n 26 (l 7 0x95fb15d47ebacf375d082) (l 8 0xba57e0b15d47ebacf375d082)) (n 26 (l 8 0xeb895fb15d47cf375d492082) (l 9 0xeb8ba57e0b15d47cf375d492082)))))))))) (n 37 (n 49 (n 11 (l 6 0xe2fceab2355e4d2820) (n 19 (l 7 0xcefb2355eeba8201c7082) (n 21 (n 42 (l 6 0xe2f8e38204921c7082) (l 7 0xeb8bf38e38204921c7082)) (n 42 (l 7 0xe2fb2382079e4921c7082) (l 8 0xeb8bf3b2382079e4921c7082))))) (n 44 (l 8 0xebae2fcea81a79d4d22c21c1) (n 7 (n 19 (l 7 0xcef81a8dd795ebaa28082) (n 26 (n 42 (l 6 0xe2fa2875d555492082) (l 7 0xeb8bf3a2875d555492082)) (n 29 (n 42 (l 6 0xe2fa28820555492082) (l 7 0xeb8bf3a28820555492082)) (n 42 (l 7 0xe2f795a288e3820492082) (l 8 0xeb8bf3795a288e3820492082))))) (n 42 (n 26 (l 7 0xe2f2c2541b6da2875d492) (n 1 (l 7 0xe2f79d2c2b6da28820492) (l 8 0xe2f8dd7952c2b6da28820492))) (n 26 (l 8 0xeb8bf5ced4d22c2541a2875d) (n 47 (n 1 (l 7 0x79d4d2eba2c2b6da28820) (l 8 0x8dd7954d2eba2c2b6da28820)) (n 1 (l 8 0xeb8ced79d4d22c2d75a28820) (l 9 0xeb8ced8dd7954d22c2d75a28820)))))))) (n 42 (n 7 (n 26 (l 7 0xe2fa1fb1548e75d082000) (n 31 (l 6 0xe2fc5db1548e082000) (n 29 (l 7 0xe2fa28b1548e820082000) (l 8 0xe2fc68b2355e48e820082000)))) (n 26 (l 8 0xe2fb6ca1f75c48e2c2541000) (n 29 (l 8 0xe2fb6c81f48ea032c2541000) (n 31 (n 1 (l 7 0xe2fb6c48e2c271c0c3000) (l 8 0xe2fc6db1548e2c271c0c3000)) (n 44 (l 8 0xe2f81c48e2c2c4179e0c3000) (l 9 0xe2fc6d06355e81c48ea032c2000)))))) (n 49 (n 58 (n 31 (l 7 0xcf3beeb154d20c7861082) (l 8 0xcf3beeb2386055e4d20c7082)) (n 7 (n 31 (l 7 0xbeeb15861e1348ecc0082) (l 8 0xbeeb2386055ee1348ecc0082)) (n 19 (n 31 (l 7 0xbeeb152c20c3cc086138e) (l 8 0xbeeb2386055e2c20c3cc038e)) (n 31 (l 8 0xbeee21b1548e2c20c3cc071c) (l 9 0xbeeb23e2155e81c48e2c20c3cc0))))) (n 7 (n 26 (n 56 (l 7 0xa1faebb1548ecc075d082) (l 8 0xbeba1f85db15cc0e8e493082)) (n 31 (n 47 (l 6 0x85db154d348ee80082) (n 56 (l 7 0xaebb1548ecc0bae75d082) (l 8 0x85daebb15cc0e8e493bae082))) (n 44 (l 8 0xebae1348e033bee86075e082) (n 47 (l 8 0x8dd8607954d348ee80a28082) (n 29 (n 58 (l 7 0xba84d2cf3aeb820555082) (l 8 0xba8e1348ecc0aeb820555082)) (n 56 (l 8 0xba879548ecc0aeb8e3820082) (l 9 0xba8860795cc0e8e493aeb8e3082))))))) (n 44 (n 58 (l 8 0x81f85d79abafcc34d2082041) (n 26 (l 8 0x85d713e2f48e2c2cc07df041) (n 19 (n 51 (l 7 0x86181f79d2c2bae38e041) (n 29 (l 7 0xbee81f2c238e0c3041000) (l 8 0xbee8607de2c238e0c3041000))) (n 29 (l 8 0xe38bee81f48e2c20c3cc0041) (l 9 0xbeee217de81c48e2c20c3cc0041))))) (n 26 (n 58 (l 8 0xcedd75beba1f85d4d2541082) (n 47 (l 8 0xa1f85d71348e2c2541b6d000) (n 19 (l 8 0xd40ceda1f85d2c2541aeb38e) (l 9 0xd40cede21a1f75c48e2c2541aeb)))) (n 47 (n 28 (n 31 (l 7 0x48e2c2541b6d8610c3000) (l 8 0x8c155e48ea032c2b6d861000)) (n 31 (l 8 0x85d4d348e2c2541e80b6d0c3) (n 29 (l 8 0x4d348ea032c2541e80b6d820) (l 9 0x8608c155e4d348ea032c2e80b6d)))) (n 58 (n 31 (l 8 0xbad85d4d2cc3541d75aeb082) (n 29 (n 3 (l 7 0xbad4d2541d75aeb820082) (l 8 0xcedba84d2541d75aeb820082)) (n 1 (n 3 (l 7 0xbad8604d2d75aeb79e082) (l 8 0xcedba88604d2d75aeb79e082)) (n 3 (l 8 0xbad8607954d2d75aeb8e3082) (l 9 0xcedba88607954d2d75aeb8e3082))))) (n 29 (n 40 (l 8 0xd40cede1348e2c2541aeb820) (l 9 0xbad81fe1348ed40cc32c2541aeb)) (n 31 (l 9 0xbade214dc48ed40cc32c2541aeb) (n 19 (n 51 (l 8 0xba88608c155e2c2d75aeb38e) (l 9 0xbad8608c155ea032c2d40aeb38e)) (n 51 (l 9 0xba8e218c155e81c48e2c2d75aeb) (l 10 0xbade218c155e81c48ea032c2d40aeb)))))))))))))))

private theorem c39 : P 372669776598419599 11 := chk_P d39 372669776598419599 11 (by decide +kernel)

private def d41 : Cert :=
  n 1 (n 34 (n 41 (l 7 0xeb8df3d6c7df20269a34d) (n 51 (l 7 0xeb8d6c95f69a49234d082) (l 8 0xeb8ab5b2d95fdd2bcd20269a))) (n 41 (l 8 0xe08cf77f6d6c08be9c79a84d) (n 58 (l 8 0xd6fcedb287e584d79a202492) (n 31 (n 47 (l 6 0xb6caa1dd22c271c69a) (n 33 (l 6 0xd6cb73dd22c271c69a) (n 51 (l 7 0xd6c2c2e3871c69a49234d) (l 8 0xb6cd6add22c2e3871c69a34d)))) (n 51 (l 8 0xdb5b2895c79ae3884d08b492) (n 33 (l 8 0xd6fdadb2879add22cb08871c) (l 9 0xdadd6ab2895c79add2bcde0808b))))))) (n 31 (n 42 (l 8 0xb15b47dd2d38722c5abcd2c2) (n 47 (l 8 0xdf7e9c1edb154b48a1c5a2c2) (n 55 (l 8 0xe38d35b69b2689c84d2c269a) (n 45 (l 8 0xeb8722992d3584d2c269a555) (n 11 (l 8 0x992a55b35e38d33c5a84d71c) (n 52 (l 8 0xb2c5699a2c5a84deba707082) (n 28 (l 8 0x992a55b35c5ae3884dcf3082) (l 9 0xeb8b15a529a2c5a84dd47cf3082)))))))) (n 34 (n 51 (l 8 0xeb8c5ab15965a52d47c0234d) (n 53 (l 8 0xeb8202c2d555dd2a6569a34d) (n 41 (l 8 0xeb71c80b0c5ad34e05b2c34d) (n 56 (l 8 0xc5ab15b47dd2aaa96534d082) (n 55 (l 8 0xb6cc2abcd088d3496569a145) (n 45 (l 8 0xeaad12bcd20296569a555145) (l 9 0xeaac5ab15d12bcdc02207965145))))))) (n 41 (n 53 (l 8 0xe38c1ceb7cc808b79a84d9a6) (n 56 (l 8 0xcf3df1b2669edb608b1dc34d) (n 2 (l 8 0xeba707df1b2669e84dd34cc5) (l 9 0xeb62072c5cf4df1730b2669e84d)))) (n 53 (n 55 (l 8 0xb6dc1c96679a84de0808ba28) (n 48 (l 8 0x8da79596599284de8bcc8a28) (n 8 (l 8 0x95c8da79599284de8bb6da28) (l 9 0xeb8ced7258da79599284d2c2a28)))) (n 51 (n 28 (n 44 (l 7 0xc7169ee3884ddb608b492) (l 8 0xc686a3795992e3884ddb608b)) (n 44 (n 2 (l 7 0xeb8c7169e96584d4921c7) (l 8 0xeb6e30c7169e96584d2c7492)) (n 2 (l 8 0xeb8c686a379596599284d1c7) (l 9 0xeb6e30c686a379596599284d2c7)))) (n 56 (n 44 (l 8 0xd822c7725c7169edd2aaa34d) (n 55 (l 7 0xdadaa695c79a08ba2834d) (n 7 (l 8 0xc686a3795aaa965992d8234d) (l 9 0xdadc686a395c795aaa99208b34d)))) (n 55 (n 2 (n 38 (l 7 0x79a84dd34b6da2871c145) (l 8 0xbcd86ab6db2895c79ad34145)) (n 38 (l 8 0xdadc1c79a84d2c5d34a28208) (n 33 (l 8 0xdadb28c1c79a2c5d34bef208) (l 9 0xdadc2ab2872579abcd2c5d34208)))) (n 38 (n 2 (l 8 0xe9c1edc686a379584dd34145) (n 7 (l 8 0xeb6c686a379584dd34c30145) (n 26 (n 58 (l 7 0xc2d84dd34a28555208145) (l 8 0xdadc1c84d2c5d34a28555208)) (n 45 (l 8 0xe9c79584d2c5d34a288e3208) (l 9 0xeb6730c6879584d2c5d348e3208))))) (n 45 (n 11 (l 8 0xbcd86a95c8da795d12a28208) (n 33 (l 8 0xe9c8da795d12202befa28145) (l 9 0xeaa7258da795d12bcd202a28145))) (n 2 (n 26 (l 8 0xeaabcd865a28b15d12707145) (l 9 0xeaac68bcd865b2355ed12707145)) (n 28 (n 26 (l 8 0xbcd86aa28b15d122c5db6208) (l 9 0xbcd86ac68b2355ed122c5db6208)) (n 11 (n 26 (l 8 0xc2abcd865a28b15d12db6208) (l 9 0xc2ac68bcd865b2355ed12db6208)) (n 26 (l 9 0xeb6ab0bcd865a28b15d12207145) (l 10 0xeb6ab0c68bcd865b2355ed12207145))))))))))))))

private theorem c41 : P 431139875977439654 11 := chk_P d41 431139875977439654 11 (by decide +kernel)

private def d43 : Cert :=
  n 51 (n 44 (l 8 0xdb67de6aee2134e4a908bc41) (n 49 (l 8 0xa6355e7f6e2134e4a608bbae) (n 31 (n 18 (l 7 0xb9ae3884d2c2541d75aeb) (l 8 0xa55066e21b9a34e2c2d75aeb)) (n 41 (l 8 0xdb5e21bae69e34e08b981aeb) (n 1 (l 8 0xdb5ba869ee3884d39208baeb) (l 9 0xdb5ba8e2134e4a66a379508baeb)))))) (n 53 (n 35 (n 8 (l 7 0xbad79599284da03aeb2cb) (l 8 0xbade2134e4a6795a032c2aeb)) (n 8 (n 21 (l 7 0xa280dabad99284daeb2cb) (n 46 (l 7 0xa5284d981aeb79e2cb0c3) (l 8 0xdd2a6da0369e84d981aeb2cb))) (n 18 (n 26 (l 7 0xa1fe3884d2c2541b6daeb) (l 8 0xbad7dee3884da032c2541aeb)) (n 21 (l 8 0xbade21683a1f34e2c2aeb9a6) (n 40 (l 8 0xe2179a34e2c2981df7b6daeb) (l 9 0xdeeb69e217de34e6832c2981aeb)))))) (n 41 (n 5 (n 26 (l 7 0xd2bb2684ddb6088df7000) (n 43 (l 7 0xdee84d202d839a679e000) (l 8 0xd2edf1b2684d202d8379e000))) (n 8 (n 26 (n 1 (l 6 0xb2b84ddf7db62cb000) (l 7 0xd2bb2684ddf7db62cb000)) (n 1 (l 7 0xdeeb2b84dd8379e2cb000) (n 43 (l 7 0xdee84dd839a679e2cb000) (l 8 0xd2edf1b2684dd8379e2cb000)))) (n 26 (n 52 (l 7 0xb26d9f86134e08bdf7000) (l 8 0xb2be21d9f34e08b981df7000)) (n 52 (l 8 0xdf1b267de86134e2c2d83000) (n 49 (l 8 0xb26e217de34e2c2d83bae000) (l 9 0xdeeb2be217de34e2c2d83981000)))))) (n 46 (n 1 (l 8 0xb2be087de84d39208bd83000) (n 31 (l 8 0xc6be2134e4a6b152c20c3000) (n 14 (l 8 0xc6b9a6b23e2155e2c2d83000) (n 44 (n 2 (l 7 0x84de05c7179e4920c3000) (l 8 0x84d2c5e08d83c7179e492000)) (n 2 (l 8 0xc6b79599284de058e30c3000) (l 9 0xc6b79599284d2c5e08d838e3000)))))) (n 1 (n 8 (n 3 (n 43 (l 6 0xdd284db6d79e2cb000) (l 7 0xb6cbcd86add279e2cb000)) (n 43 (l 7 0xdad79add284da282cb000) (l 8 0xdadbcd86ab2879add22cb000))) (n 54 (n 13 (l 7 0xaeab2879add2e382cb000) (n 43 (l 7 0xe2179adf748ea282cb000) (l 8 0xe2f86ab2879adf748e2cb000))) (n 13 (n 40 (l 7 0xaea79add22c2e38b6d000) (l 8 0xb6caea7dedd26832c2e38000)) (n 40 (n 18 (l 7 0xe38bebaa179a2c2b6d000) (n 33 (l 7 0xbeb79a2c2df7b6d38e000) (l 8 0xe2faea79a2c2df7b6d38e000))) (n 43 (l 8 0xe217dedf748e6832c2b6d000) (l 9 0xe2fb6c86a7dedf748e6832c2000)))))) (n 31 (n 43 (l 8 0xe2134e4a6dd56832c2b6d000) (n 18 (l 8 0xc6de38bcd86ab156832c2000) (n 13 (l 8 0xdf7c6db15e349aa6832c2000) (n 38 (l 8 0xc6dd34e21dd56832c238e000) (n 49 (l 8 0xd34e2f86ab152c238e0c3000) (l 9 0xd34e2fdd5b2d86a6832c238e000)))))) (n 44 (n 56 (l 8 0xd83c7169edd238d08baaa000) (n 14 (l 8 0xdf1aa1d8369e08bd34bef000) (l 9 0xd12df1bcd86ad8369e0882c5000))) (n 49 (n 56 (l 8 0x795aaa99238d2c2d838e3000) (n 14 (l 8 0xbe6aa17952c2d83d348e3000) (n 2 (n 38 (l 7 0x79584dd348e31450c3000) (l 8 0xbcd86a795d128e31450c3000)) (n 38 (l 8 0x79584d2c5d83d348e3208000) (l 9 0xbcd86a795d122c5d838e3208000))))) (n 56 (n 3 (l 8 0xaea992de355e38d2c2b6d000) (n 18 (l 8 0xdadaea8da79508ba2834d000) (n 2 (n 21 (l 7 0xaebaa68da38db6da28000) (l 8 0xaebaa6de369e38db6da28000)) (n 21 (l 8 0xdadaebaa68da38da282cb000) (l 9 0xdadaebaa6de369e38da282cb000))))) (n 14 (n 3 (l 8 0xd2bbe6de3aa155e2c2b6d000) (n 42 (n 2 (n 21 (l 6 0x8dad34befb6da28000) (l 7 0xde369ed34befb6da28000)) (n 21 (l 7 0xdad8dad34befa282cb000) (l 8 0xdadde369ed34befa282cb000))) (n 2 (n 21 (l 7 0xd2bbe68dab6da28861000) (l 8 0xd2bbe6de369eb6da28861000)) (n 21 (l 8 0xdadd2bbe68daa288612cb000) (l 9 0xdadd2bbe6de369ea288612cb000))))) (n 2 (n 18 (n 26 (n 13 (l 6 0xaeab6da28555145000) (l 7 0xbebaa1b6da28555145000)) (n 13 (l 7 0xaea795a03b6d8e3145000) (l 8 0xbebaa1795a03b6d8e3145000))) (n 26 (n 42 (l 7 0xdd5bcdd34b6da28145000) (l 8 0xd2bbe6361dd5b6da28145000)) (n 42 (l 8 0xde355ebcda03d34b6d145000) (l 9 0xd2bbe6de336155ea03b6d145000)))) (n 3 (n 18 (n 13 (l 7 0xaea7952c5b6d8e3208000) (l 8 0xbebaa17952c5b6d8e3208000)) (n 42 (l 8 0xde355ebcd2c5d34b6d208000) (l 9 0xd2bbe6de336155e2c5b6d208000))) (n 18 (n 13 (l 8 0xdadaea8da7952c5a28208000) (l 9 0xdadbebaa18da7952c5a28208000)) (n 42 (n 21 (l 8 0xdad8dabcd2c5d34a28208000) (l 9 0xdadde369ebcd2c5d34a28208000)) (n 47 (n 21 (l 8 0xdad8da2c5d34a28861208000) (l 9 0xdadde369e2c5d34a28861208000)) (n 21 (l 9 0xdadd2b8da84d2c5a289a6208000) (l 10 0xdadd2bde369e84d2c5a289a6208000))))))))))))))))

private theorem c43 : P 142707034798975279 11 := chk_P d43 142707034798975279 11 (by decide +kernel)

private def d45 : Cert :=
  n 42 (n 1 (l 8 0xe2f34e4b7b6c6832c288075d) (n 7 (l 8 0x61238dbf8d1dc5ab15880082) (n 18 (l 8 0xb6dc5db15e38bcd6832c2880) (l 9 0xe2fd1dc6db18dd534e6832c2880)))) (n 47 (n 7 (l 8 0xd34761c5ab15880e8e493082) (n 49 (l 8 0xb15861880e8ed344932c20c3) (l 9 0xdd5074b2d761880e8e4936832c2))) (n 52 (n 7 (l 8 0xa55b26621c5a880e8e353082) (n 34 (l 8 0xdf7c6da55b18e8e353683082) (n 44 (l 8 0xdf18614d334e6832c2e80a69) (n 58 (l 7 0xc6d858a553536839a6082) (n 13 (l 8 0xdf7c6da556832c29a6618000) (n 49 (l 8 0x858a552c29a64d338e0c3000) (l 9 0xdd5a6d8586832c29a64d338e000))))))) (n 49 (n 18 (l 8 0xeb8cf3022b1584d0c72c2bae) (n 11 (l 8 0xa55b26621e1334e0c3cc0bae) (n 33 (l 8 0xa55b26cc0e8e0c7bae4d3082) (n 0 (l 8 0xa559a6b18e1334e1c3bae082) (n 44 (n 3 (l 7 0xebae1338dbaea698a2082) (n 13 (l 7 0xeb8cf3baea698a21c7082) (l 8 0xe13e8ecf3baea698a21c7082))) (n 3 (l 8 0xebae1338d9a2a55bae618082) (n 13 (l 8 0xeb89a2a55cf3bae6181c7082) (l 9 0x9a2a55e13e8ecf3bae6181c7082)))))))) (n 7 (n 18 (l 8 0xeb80338abb9ab1575d84d082) (n 33 (l 8 0xa55aebb26b9acc0e8e4d3082) (n 44 (n 0 (l 6 0xb9ae1334ea6975d082) (n 13 (l 7 0xeb8b9acf3a698a275d082) (l 8 0xb9ae13e8ecf3a698a275d082))) (n 0 (l 8 0x99db9aa55e1334eaeb618082) (n 13 (l 8 0xeb8ae299db9aa55cf3618082) (l 9 0xae299db9aa55e13e8ecf3618082)))))) (n 18 (n 0 (l 8 0xbadb2be3875d84d6832c2541) (n 33 (l 8 0xcf3b6e683d75b2beba2c2541) (n 44 (l 8 0xeb8cc36ae8a22c275d34d041) (n 11 (n 3 (l 7 0xbad541e38d75aeb75d34d) (l 8 0xcedb9a541e38d75aeb75d34d)) (n 3 (l 8 0xeb8badae2541d7575d34d082) (l 9 0xeb8cedae2b9a541d7575d34d082)))))) (n 44 (n 58 (l 8 0xcc36ae8a285d353a69082041) (n 33 (l 8 0xdee6832c2cc0a694d338e041) (n 51 (l 8 0xb9ae1334e8a22c2a6975d041) (l 9 0xdeee1334e6832c2880a6975d041)))) (n 33 (n 51 (l 8 0xa55066b9ae8e2c2d75aeb4d3) (n 58 (l 8 0xbada55066683d75aeb4d3082) (n 21 (l 8 0xbad6832c2d40aeb9a64d338e) (l 9 0xdeeb696832c2981d40aeb4d338e)))) (n 58 (n 1 (l 8 0xcc36aeb69ae24cdd7575d082) (n 45 (l 8 0xae299d4cd683d75618555082) (l 9 0xcc36aeae299da554cdd75618082))) (n 34 (n 21 (n 3 (l 7 0xbade1334ed7575d618082) (l 8 0xcedb9ae1334ed7575d618082)) (n 45 (l 8 0xe1334e683601df7d7575d082) (n 3 (l 8 0xdeee1334e601d75a6975d082) (l 9 0xdf3b9ae1334e601d75a6975d082)))) (n 51 (l 9 0x99db9aa55058e1334e2c2d75aeb) (n 1 (l 9 0xdeeb69e1334e6832c2d40aeb75d) (n 46 (l 9 0x99da55e1334e2c2d40aeb6180c3) (l 10 0xdd5a6d99de1334e6832c2d40aeb618)))))))))))))

private theorem c45 : P 412921893082654863 11 := chk_P d45 412921893082654863 11 (by decide +kernel)

private def d47 : Cert :=
  n 1 (n 34 (n 14 (l 7 0xb6cde0e38bdb68375d082) (n 26 (l 7 0xb6cdd2e38bcd20296575d) (l 8 0xb6cde049be38bcd94320275d))) (n 3 (n 8 (l 7 0xb6cde079d49bbcd2cb000) (l 8 0x6d238dbf8b6cde079d2c2000)) (n 14 (l 8 0xe2f6da837dadb2879d08b000) (n 2 (n 26 (l 7 0xb6db28dd2e38bcd94075d) (l 8 0xb6db28de079d49be38bcd940)) (n 26 (l 8 0xdadb28dd2bcde0894075d2cb) (l 9 0xdadb28de079d49bbcde089402cb)))))) (n 26 (n 14 (n 34 (l 6 0xb47dd5b18bf8d1d082) (n 44 (l 6 0xdf71cb0b6e2fd1d000) (n 7 (l 7 0xe38d1dbd8d82a28555000) (l 8 0xdade38d1dbd8dd508ba28000)))) (n 7 (l 8 0xa22025d1d498b15bcde05d82) (n 34 (l 8 0x612dd5b2dd1dbcde05202965) (n 44 (l 7 0x2c5e080b6dd2d1dbcd940) (n 56 (l 8 0xdad612dd508b940a2875d34d) (l 9 0xdadd1d498dd5bcd0882c5940a28)))))) (n 34 (n 14 (l 8 0xe2f6d5de0d1dc6db181c3082) (n 55 (l 8 0xd1db6db186dbbcde05943202) (n 47 (l 8 0xb470e5c5db15820d12202145) (n 52 (l 8 0xc71b470e56d5b1820234d145) (n 7 (n 18 (l 7 0xc5db15e0596582034d082) (l 8 0xc5d6d5b18e0596582034d082)) (l 9 0x6126d5b2dc5de0594320282034d)))))) (n 55 (n 14 (l 8 0xdad0e8b1879dd38bdb08b000) (n 47 (l 8 0xdb6b6ca03d3475e0882c5940) (n 2 (l 8 0xd1d798b2de05a039406db34d) (n 3 (l 8 0xd1d798b2d2c5e086db34d000) (l 9 0xdadd1d798b282c5e089406db34d))))) (n 14 (n 44 (n 29 (l 7 0xdb60c72c2e38bdb820000) (n 2 (l 7 0xe38d20bdb1c3c7179e000) (l 8 0xe38d20bdbd831cbc7179e000))) (n 29 (n 3 (l 7 0xe38bd86d52c2b6d820000) (n 47 (l 7 0xdb6b472c2a28820555000) (n 2 (l 7 0x6d5b47e38a28820618000) (l 8 0xdad6d51cbe38a28820618000)))) (n 3 (l 8 0x6d5798bf8c6dd202c28e3000) (n 45 (l 8 0x6d5798bf8d202c2a288e3000) (l 9 0x6d5798bf8c68d20d822c78e3000))))) (n 44 (n 52 (n 2 (l 7 0x6dbbcd1c3940c7179e145) (l 8 0x6dbbcdd831c82c5940c7179e)) (n 2 (l 8 0xc7175e6d2bcde051c3940820) (n 3 (l 8 0xc7175e6d2bcd2c5e08820000) (n 47 (l 8 0xc7175e2072c5940db6820492) (n 5 (l 8 0xc7175e6d2207940db682034d) (l 9 0xc7175e6d2e081cb940db682034d)))))) (n 3 (n 29 (n 47 (l 7 0x2022c5b6d820555492000) (n 2 (l 7 0x6126d5e05b6d82034d000) (l 8 0x6126d52c5e08b6d82034d000))) (n 47 (l 8 0xc6d795820d122022c58e3000) (n 18 (n 2 (l 7 0xc6d795e058e382034d000) (l 8 0xc6d7952c5e088e382034d000)) (n 56 (l 8 0xc6d6d57982c28e382034d000) (l 9 0xc6dd206d57982022c58e334d000))))) (n 29 (n 47 (n 2 (l 7 0xb47940a28820555492145) (l 8 0xdad1c82c5940a28820555492)) (n 2 (l 8 0x6126d5b47e05940a2882034d) (n 7 (l 8 0x6126d5e05940db6a2882034d) (l 9 0xdad6126d52c5e08940a2882034d)))) (n 47 (n 2 (l 8 0xc68795820d12b479408e3145) (l 9 0xdadc68795820d121c82c59408e3)) (n 2 (n 18 (l 8 0xc68795b47e059408e382034d) (l 9 0xc68d206d5798b47e059408e334d)) (n 7 (n 18 (l 8 0xc68795e05940db68e382034d) (l 9 0xc68d206d5798e05940db68e334d)) (n 18 (l 9 0xdadc687952c5e089408e382034d) (l 10 0xdadc68d206d57982c5e089408e334d))))))))))))

private theorem c47 : P 131362147809913263 11 := chk_P d47 131362147809913263 11 (by decide +kernel)

private def d48 : Cert :=
  n 47 (n 1 (n 34 (l 8 0xeba3a5de0683b6c49320275d) (n 58 (l 7 0x81a79d8650e8b2d4d2202) (n 3 (l 8 0xb6cdf782175e49338808b000) (l 9 0x85d79a837dadb2849338808b940)))) (n 34 (n 14 (l 8 0xd1ddf781ac6db151c34d3082) (n 55 (l 8 0xc30b6cd1d9650da0884d3145) (n 3 (l 8 0xb6dc5dd20b15493202eba145) (n 45 (l 8 0xd1d81a493202eba965555145) (n 52 (l 8 0xc5ab15c02207eba9654d3145) (l 9 0x81ac5db154d2c02207eba965145)))))) (n 55 (n 3 (n 29 (l 6 0x38e14b202b6c4d3000) (n 2 (l 7 0xb6c385d3486179e4d3000) (l 8 0xb6c2c5388d3486179e4d3000))) (n 2 (l 8 0xb6db28d3476179a3859404d3) (l 9 0xdadc00961774b2879a2c53884d3))) (n 3 (n 29 (l 8 0x38e14b202b6db15493e80820) (n 14 (l 8 0xc6db23d3482155e2c24d3000) (l 9 0xc6db23d3482155e4932022c5e80))) (n 14 (n 29 (l 8 0xdb6b472c281aa28b154d3000) (n 26 (n 44 (l 6 0xd822c7d348614d3000) (n 2 (l 7 0xb47d34a288615554d3000) (l 8 0xdad1cbd34a288615554d3000))) (n 44 (l 8 0xd34821d822c7c7179e4d3000) (n 45 (l 8 0xd348217952c2a288e34d3000) (l 9 0xc68d34821795d822c78e34d3000))))) (n 29 (n 2 (l 8 0xeba02581aa28b154d2b47145) (l 9 0xeb6b7002581aa28b154d21c82c5)) (n 45 (l 9 0xe809618346a37954932022c5a28) (n 2 (n 26 (l 8 0xe80961a28b15d344931c7145) (l 9 0xe80961834c68b2355e4931c7145)) (n 26 (l 9 0xeb6030961a28b15d344932072c5) (l 10 0xeb6d20865030c68b2355e4932072c5)))))))))) (n 1 (n 33 (n 45 (l 8 0x38808beb7035a0369e493aeb) (n 58 (l 8 0xd75b2bcc3baea2969e493202) (n 3 (l 8 0xdeeb2ba6949338808bd4079e) (l 9 0xdb5033deeb2ba2969e20e49308b)))) (n 34 (n 14 (n 26 (l 6 0xdf3d6cb69e1375d082) (n 45 (l 7 0xde0e13d7575d6db0c3082) (l 8 0xdeed6c829e13cc375d6db082))) (n 55 (l 8 0xd6cb6994369be384cd20275d) (n 26 (l 8 0xeb8d6cb73965a524cd20275d) (n 41 (l 8 0xeb8d6c4cdcc3202bae75d6db) (n 8 (l 8 0xd6cb6e6d24cd943eba82075d) (n 19 (n 45 (l 7 0x943ebad7582075d6db082) (l 8 0xcc396ed6ceba82075d6db082)) (n 45 (l 8 0xeb86d2943d7582075d34d082) (l 9 0xeb8cc396ed6c6d282075d34d082)))))))) (n 37 (n 54 (l 8 0x81a6d2df3238b2879d4cd2cb) (n 55 (l 8 0xd75b6db2879d69b4cde0808b) (n 8 (l 8 0xd75b6db2881a79d6d24cde8b) (l 9 0xeb8cedd75b2881a79d6d24cd2c2)))) (n 58 (n 26 (l 8 0xcedd75aebb28a524cd20275d) (n 40 (l 8 0xced79d6d24cd202d75aeb820) (l 9 0xbadd75b2ba6079d49b4cdcc3202))) (n 18 (n 3 (l 8 0xbadb2b79de0808bd4082034d) (n 44 (l 8 0xbae6a079de08db608bcc034d) (n 2 (l 8 0xd40cedba86a079de38aeb34d) (n 26 (n 51 (l 7 0xdb5e38aeba2875d34d2cb) (l 8 0xdade08d40aeba2875d34d2cb)) (n 45 (l 8 0x79de08d40aeba2882034d2cb) (l 9 0xe08cc0d76ba879daeb82034d2cb)))))) (n 26 (n 8 (l 8 0xdada68b2b4cdd40df775d2cb) (l 9 0xdadd40cf7a68b2be1334e08b75d)) (n 45 (n 8 (l 8 0xde079d4cda03d40aeb6db2cb) (l 9 0xde079de1334ea032c2d40aeb6db)) (n 8 (n 40 (l 8 0xde079d4cddb6d40aeb6db2cb) (l 9 0xdeeb2b82979d4cdd83d406db2cb)) (n 40 (l 9 0xdb5033de079de1334e08baeb6db) (n 51 (l 9 0xdb5b2ba6079de1334e08bbae6db) (l 10 0xdeeb2b82979de1334e2c2d83d406db))))))))))) (n 34 (n 55 (n 14 (l 8 0xb69d75d1db18e136db683082) (l 9 0xb69943c38202175d1d69bb184cd)) (n 14 (n 45 (l 8 0xd75820d1d6d5e13683618082) (n 52 (l 7 0xc7169b569b180c74d3082) (l 9 0xd470f3a6055b6aec5db18e13082))) (n 45 (l 9 0xeb81759436a0d1d4986d54cd202) (n 52 (n 3 (l 8 0xa6955bb184cd202ebac71145) (l 9 0xc5a6d5a65b184cdc02207eba145)) (n 3 (n 18 (l 8 0xeb8175c5db15202bae82034d) (l 9 0xeb8175a60c5d55bb184cd202bae)) (n 56 (n 26 (l 8 0xb15612a65d47cf375d34d082) (n 41 (l 8 0xc5db18d47cf3bae6db34d082) (n 44 (l 8 0xba5c5d6d2cf382034d1c7082) (l 9 0xba5c5d6126d5d47cf382034d082)))) (n 18 (n 53 (l 8 0xcc80b0ba56a0eba75d55534d) (l 9 0xba56a0c5db15c02207cc5eba34d)) (n 26 (n 8 (l 8 0x965a55b184cdd45ebac3075d) (l 9 0x965a55b184cdcc5d47c02eba75d)) (n 53 (l 9 0xcc80b0ba5a6055b4cdeba75d618) (l 10 0xba5a60c5d55bb184cdc02207cc5eba)))))))))) (n 55 (n 37 (n 56 (l 8 0xd75dada28b1879d69b08b34d) (l 9 0xdb5b70d1d798b2869b4cd14b088)) (n 44 (n 56 (l 7 0x79dd8369b38d08ba69000) (n 2 (l 8 0xd3475e85b353385683a69000) (l 9 0x85bd8369e7743532c5388c00a69))) (n 48 (n 29 (l 8 0xdb5a686da4cd14baeb618208) (n 33 (l 8 0xdb5d2ba6879a14b9a64d3208) (l 9 0xdb5d2ba686da7984cd14b9a6208))) (n 33 (n 53 (l 8 0xb69a0369e38808baeb9a64d3) (n 2 (l 8 0xd2bb69a0369e3859a64d3000) (n 3 (l 8 0xd2bb692c53889a679e4d3000) (l 9 0xdadd2ba6879a2c53889a64d3000)))) (n 5 (n 3 (l 8 0xd2bb697667984cd2026db000) (l 9 0xdadd2ba687666da7984cd088000)) (n 52 (n 2 (l 8 0xb69a0369b7984d334e9a6000) (n 3 (l 8 0xb697984cd3889a66db2cb000) (l 9 0xdada686da7984cd3889a62cb000))) (n 54 (n 30 (n 8 (l 7 0xa684cdaeb9a66db2cb000) (l 8 0xa68e1334eaeb9a66db2cb000)) (n 8 (l 8 0xa6899d6da4cdaeb6182cb000) (l 9 0xa6899d6dae1334eaeb6182cb000))) (n 8 (l 9 0xb6999da0369b7984cdd40aeb2cb) (l 10 0xb6999da0369b798e1334e2c2d40aeb))))))))) (n 37 (n 44 (n 56 (l 8 0xc7175e6a06d2d822c7cf334d) (n 2 (l 8 0xc5dd2069e6d24cdcc5eba1c7) (n 26 (l 8 0xcf32072c5eb675dd124cdc30) (n 52 (l 8 0xeb64cd2072c5c71c3079e6db) (n 11 (l 8 0xc7175e6d24cdcc8db6c30820) (l 9 0xeb6c7175e6d24cd207cc5c30820)))))) (n 52 (n 2 (l 8 0xc686a36d57984cdb47eba145) (l 9 0xeb6b70c686a36d57984cd1c82c5)) (n 26 (n 56 (n 7 (l 7 0x612d82cf3a2875d55534d) (l 8 0xdb5b7361208ba2875d55534d)) (n 2 (n 5 (l 7 0x6124cdb47ebaa2875d555) (l 8 0xd47b736124cdebaa2875d555)) (n 7 (l 8 0xeb66124cdcc5c30a2875d555) (n 5 (l 8 0xeb6b706124cda2875d555208) (l 9 0xdb5b706124cde8bcc8a2875d555))))) (n 45 (n 56 (n 30 (l 7 0x6d22c2d75a288e382034d) (l 8 0x8dd6126d52c2d75a2882034d)) (n 11 (n 18 (l 7 0x8dd795d75a2882034d208) (l 8 0x8dd6d57984cdd75a28820208)) (n 18 (l 8 0x8dd795d45202ebaa2882034d) (l 9 0x8dd6d57984cdd45202ebaa28820)))) (n 56 (n 29 (n 2 (l 7 0x6126d5d47cf3a2882034d) (l 8 0xdb56126d51cbcf3a2882034d)) (n 53 (n 18 (l 7 0x7952c2cf3a288e382034d) (l 8 0x6d57982c2cf3a288e382034d)) (n 2 (n 18 (l 7 0xc68795cf38e382034d1c7) (l 8 0xc686d5798cf38e382034d1c7)) (n 18 (l 8 0xc687952c7db6cf38e382034d) (l 9 0xc686d57982c7db6cf38e382034d))))) (n 2 (n 18 (l 8 0xc68763795cc5d47eba82034d) (l 9 0xc687636d57984cdcc5d47eba820)) (n 53 (n 18 (l 8 0x8dd795e8bcc8c30a2882034d) (l 9 0x8dd6d57984cde8bcc8c30a28820)) (n 11 (n 18 (l 8 0xc68763795cc8db6c3082034d) (l 9 0xc687636d57984cdcc8db6c30820)) (n 18 (l 9 0xeb6c68763795207cc5c3082034d) (l 10 0xeb6c687636d57984cd207cc5c30820)))))))))) (n 44 (n 56 (n 26 (l 6 0xa5238dd822c7cc075d) (n 3 (l 8 0xa60c7175e49b38d2c2bae000) (l 9 0xa60c7175e49b38dd822c7cc0bae))) (n 14 (n 26 (l 7 0xd34761d822c7cc0a694d3) (n 29 (l 8 0xdb60c72c2a60cc0bae6db4d3) (n 3 (l 8 0xd2e82985b2c2c7179e4d3000) (l 9 0xd2e82985bd822c7cc0c7179e4d3)))) (n 26 (l 9 0xebad82c002072c5cf47613534a9) (n 51 (n 33 (l 8 0xeb60b0a694932c7c71bae79e) (l 9 0xeb60b0a60c7175e49b4cd2c7bae)) (n 2 (n 18 (l 8 0xc7175e82084d1c3e80bae145) (l 9 0xd2e829c7175e85b3531c3e80145)) (n 18 (n 3 (l 8 0xc7175e82084d2c5e80bae208) (l 9 0xeb6030c7175e82084d2072c5bae)) (n 29 (l 9 0xebad83c00a604cd1c82c5bae6db) (n 3 (l 9 0xd2e82985b3532c5e80c7179e208) (l 10 0xeb6030d2e82985b3532072c5c7179e))))))))) (n 52 (n 3 (n 14 (n 21 (l 7 0xc6d8582c29a68e34d3000) (l 8 0xc6da6379885b2c29a64d3000)) (n 11 (n 21 (l 7 0xc6d8583539a68e3208000) (l 8 0xc6da6379885b3539a6208000)) (n 21 (l 8 0xc6d858353202e809a68e3145) (l 9 0xc6da6379885b353202e809a6145)))) (n 14 (n 26 (n 41 (l 6 0x858d822c79a64d3000) (n 2 (l 7 0x858b47a289a65554d3000) (l 8 0xdad8581cba289a65554d3000))) (n 41 (l 8 0x79885bd822c7c719a64d3000) (n 45 (n 21 (l 7 0x8582c2a289a68e34d3000) (l 8 0x79885b2c2a289a68e34d3000)) (n 2 (n 21 (l 7 0xc688589a68e34d31c7000) (l 8 0xc6879885b9a68e34d31c7000)) (n 21 (l 8 0xc688582c7db69a68e34d3000) (l 9 0xc6879885b2c7db69a68e34d3000)))))) (n 45 (n 11 (n 26 (l 7 0x858353a289a6555208000) (n 33 (l 7 0x795a289a68e34d3208000) (l 8 0x6d57984cda289a68e3208000))) (n 26 (l 8 0x858353202e80a289a6555145) (n 33 (l 8 0x795202e80a289a68e34d3145) (l 9 0x6d57984cd202e80a289a68e3145)))) (n 2 (n 26 (l 8 0x858a28a55353e809a61c7145) (n 21 (l 8 0xc68858353e809a68e31c7145) (l 9 0xc68a6379885b353e809a61c7145))) (n 26 (l 9 0xeb6030858a28a553532072c59a6) (n 11 (n 21 (l 8 0xc68858353c00db69a68e3208) (l 9 0xc68a6379885b353c00db69a6208)) (n 21 (l 9 0xeb6030c688583532079a68e3145) (l 10 0xeb6030c68a6379885b3532079a6145)))))))) (n 26 (n 14 (n 45 (l 8 0x99d858e132c2d40aeba28555) (n 33 (n 53 (l 7 0xa28a552c2cf3aeb9a64d3) (l 8 0xa28a55d822c7cc0aeb9a64d3)) (n 53 (l 8 0x99da28a55e132c2cf3aeb618) (l 9 0x99da28a55e13d822c7cc0aeb618)))) (n 56 (n 41 (l 8 0xdb6d472c203399daeb61834d) (n 7 (l 8 0x99d498d82cc0aeba2855534d) (n 54 (l 8 0x99d498cc0aeba2855534d2cb) (l 9 0xd40ced99d4982c2aeba2855534d)))) (n 45 (n 11 (n 18 (l 7 0x75d84dd40aeba28555208) (l 8 0x99d858353d40aeba28555208)) (n 18 (l 8 0x75d84de80d45202aeba28555) (l 9 0x99d858353e80d45202aeba28555))) (n 0 (n 18 (l 8 0x75d84dd822072c5aeba28555) (l 9 0x99d858a28a55353d822072c5aeb)) (n 2 (n 18 (l 8 0x75d84dcc5d47ebaaeba28555) (l 9 0x99d858a28a55353cc5d47ebaaeb)) (n 18 (n 5 (l 8 0xeb675d84d207c30aeba28555) (n 7 (l 8 0xeb675d84dcf3c30aeba28555) (l 9 0xdb575d84de8bcc8c30aeba28555))) (n 5 (l 9 0xeb699d858a28a55353207c30aeb) (n 7 (l 9 0xeb699d858a28a55353cf3c30aeb) (l 10 0xdb599d858a28a55353e8bcc8c30aeb))))))))) (n 45 (n 33 (n 14 (l 8 0x795a032c2d40aeb9a68e34d3) (n 11 (l 8 0x7959a6493a03d40aeb8e3208) (l 9 0x7959a6493e80d45a03202aeb8e3))) (n 14 (l 9 0x8dd9a06d5798e13a032c2d40aeb) (n 18 (n 5 (l 8 0x8dd795a03202e80aeb82034d) (n 58 (l 8 0x8dd795a03202d75aeb82034d) (l 9 0x8dd795e0808ba03d40aeb82034d))) (n 56 (l 9 0x8dd9a06d5798a032c2d40aeb34d) (n 11 (l 9 0x8dd9a06d57984cda03d40aeb208) (l 10 0x8dd9a06d57984cde80d45a03202aeb)))))) (n 14 (n 29 (n 3 (l 8 0xa6055be132c2d40baeaeb618) (n 41 (n 53 (l 7 0xe132c2cf3baeaeb6db618) (l 8 0xe13d822c7cc0baeaeb6db618)) (n 53 (l 8 0xba86d5e132c2cf3aeb820618) (l 9 0xba86d5e13d822c7cc0aeb820618)))) (n 3 (n 33 (l 8 0xc6ba6355e2c2d40bae9a64d3) (l 9 0xc6b9a0a6355b798e132c2d40bae)) (n 33 (n 53 (l 8 0xba8a6355e2c2cf3aeb9a64d3) (l 9 0xba8c6ba6355ed822c7cc09a64d3)) (n 41 (n 53 (l 8 0x798e132c2cf3baeaeb9a66db) (l 9 0xc6b798e13d822c7cc0bae9a66db)) (n 53 (l 9 0xba89a06d5798e132c2cf3aeb8e3) (l 10 0xba8c6b9a06d5798e13d822c7cc08e3)))))) (n 33 (n 3 (n 11 (l 8 0xc6ba6355e9a6493d40bae208) (l 9 0xc6ba6355e9a6493e80d45202bae)) (n 53 (l 9 0xe8bcc80b0ba8a6355e9a6493aeb) (n 2 (l 9 0xba8c6ba6355e9a6493e80cc51c7) (n 41 (n 0 (l 8 0xc6b2072c5db6bae9a679e4d3) (n 11 (l 8 0xc6bcc8db6c30bae9a679e4d3) (l 9 0xeb6c6b207cc5c30bae9a679e4d3))) (n 0 (l 9 0xba8c6b7959a64932072c5db68e3) (n 11 (l 9 0xba8c6b7959a6493cc8db6c308e3) (l 10 0xeb6ba8c6b7959a6493207cc5c308e3))))))) (n 3 (n 18 (n 5 (l 8 0xc6b763795202e80bae82034d) (n 29 (n 58 (l 7 0x202d75baeaeb82055534d) (l 8 0xe0808bd40baeaeb82055534d)) (n 58 (l 8 0xd75c6b795202bae8e382034d) (l 9 0xc6b795e0808bd40bae8e382034d)))) (n 29 (n 56 (l 8 0xa6055b2c2d40baeaeb61834d) (n 11 (l 8 0xa6055b4cdd40baeaeb618208) (l 9 0xa6055b4cde80d45202baeaeb618))) (n 56 (l 9 0xc6b9a0a6355b7982c2d40bae34d) (n 11 (l 9 0xc6b9a0a6355b7984cdd40bae208) (l 10 0xc6b9a0a6355b7984cde80d45202bae))))) (n 18 (n 53 (n 2 (l 8 0xeb8ba88dd795cf3aeb82034d) (l 9 0xcc8e30ba88dd795e8baeb82034d)) (n 2 (n 29 (n 0 (l 7 0xba8e05aeb82055534d1c7) (l 8 0xeb8173ba8aeb82055534d1c7)) (n 0 (l 8 0xba8c6b795e058e382034d1c7) (l 9 0xeb8173ba8c6b7958e382034d1c7))) (n 56 (l 9 0xba8c6b7637952c7cc0db682034d) (n 0 (l 9 0xba8c6b7637952072c5db682034d) (n 11 (l 9 0xba8c6b763795cc8db6c3082034d) (l 10 0xeb6ba8c6b763795207cc5c3082034d)))))) (n 53 (n 41 (n 56 (l 8 0x99d7982c2cf3baeaeb6db34d) (l 9 0xe8bcc80b099d7984cdbaeaeb6db)) (n 56 (l 9 0xba88dd9a06d57982c2cf3aeb34d) (l 10 0xe8bcc80b0ba88dd9a06d57984cdaeb))) (n 56 (n 29 (l 9 0xba8a6055bd822c7cc0aeb61834d) (l 10 0xba8c6b9a0a6355b798d822c7cc034d)) (n 2 (n 29 (l 9 0xba8a6055b4cde80cc5aeb6181c7) (l 10 0xba8c6b9a0a6355b7984cde80cc51c7)) (n 29 (n 0 (l 9 0xba8a6055b4cd2072c5db6aeb618) (n 11 (l 9 0xba8a6055b4cdcc8db6c30aeb618) (l 10 0xeb6ba8a6055b4cd207cc5c30aeb618))) (n 41 (n 0 (l 9 0xc6b7984cd2072c5db6bae9a66db) (n 11 (l 9 0xc6b7984cdcc8db6c30bae9a66db) (l 10 0xeb6c6b7984cd207cc5c30bae9a66db))) (n 0 (l 10 0xba8c6b9a06d57984cd2072c5db68e3) (n 11 (l 10 0xba8c6b9a06d57984cdcc8db6c308e3) (l 11 0xeb6ba8c6b9a06d57984cd207cc5c308e3))))))))))))))))))))

private theorem c48 : P 431214645335583151 12 := chk_P d48 431214645335583151 12 (by decide +kernel)

private theorem c46 : P 431219043382094255 12 :=
  P_step 431219043382094255 42 11 131362147809913263 431214645335583151 (by decide +kernel) (by decide +kernel) c47 c48

private theorem c44 : P 431219045529577903 12 :=
  P_step 431219045529577903 31 11 412921893082654863 431219043382094255 (by decide +kernel) (by decide +kernel) c45 c46

private theorem c42 : P 431219045798013359 12 :=
  P_step 431219045798013359 28 11 142707034798975279 431219045529577903 (by decide +kernel) (by decide +kernel) c43 c44

private theorem c40 : P 431219045806401967 12 :=
  P_step 431219045806401967 23 11 431139875977439654 431219045798013359 (by decide +kernel) (by decide +kernel) c41 c42

private theorem c38 : P 431219045806401983 12 :=
  P_step 431219045806401983 4 11 372669776598419599 431219045806401967 (by decide +kernel) (by decide +kernel) c39 c40

private def d51 : Cert :=
  n 49 (n 11 (n 47 (l 7 0xb15d0492486138e0c3000) (n 4 (l 7 0xb150c3cc0bae92486138e) (l 8 0xd2ea55b266210c3cc092438e))) (n 47 (l 8 0xeec551861880e8e0c7d04902) (n 4 (l 8 0xeeccc08a1551e8e0c7902bae) (n 44 (l 8 0xd2ecc08a1e8e0c7902a69451) (l 9 0xd2eee9cc08a6858551e8e0c7902))))) (n 44 (n 11 (n 51 (l 6 0x85db9aa4492438e041) (n 46 (l 7 0x85da4492438e0c3041000) (l 8 0xdc4a6f85d683d0192438e000))) (n 46 (l 8 0x85d880e8ea44cc39021c1451) (n 51 (l 8 0x8a285d691e8ea449021c130c) (n 3 (l 8 0xdc4a6f85d880e8e902d01451) (n 4 (l 8 0x85d691880e8e9021c1bef30c) (l 9 0xdc7074be9761691880e8e90230c)))))) (n 7 (n 47 (l 8 0x85d691880e8e54cd04902efb) (n 52 (l 8 0xee98586919a6880e8e54c902) (n 34 (n 21 (l 7 0xb9ae8e604902efbcf375d) (l 8 0xee9118691e8eb8c902cf375d)) (n 4 (n 0 (n 12 (l 6 0x85d691902efbaeb38e) (l 7 0x85db9a455902efbaeb38e)) (n 12 (l 7 0x85d691e8e902efbcf3aeb) (l 8 0x85db9a455e8e902efbcf3aeb))) (n 21 (l 8 0x99db9a858cc0e8e902efbaeb) (l 9 0xee999d858691cc0e8eb8c902aeb)))))) (n 46 (n 11 (n 1 (l 7 0x85da44d40cc3aeb92438e) (n 4 (l 7 0x85dd40cc3aeb92455538e) (l 8 0x99d858a55d40cc3aeb92438e))) (n 0 (n 1 (l 7 0x85da44902aeb45138e0c3) (l 8 0x99d858129551ec3902aeb38e)) (n 1 (l 8 0xae285de8ea44cc3902d75451) (n 4 (l 8 0xefb0f3ae285d551e8e902d75) (l 9 0xcc3ee9ae299d858551e8e902d75))))) (n 51 (n 11 (n 1 (l 7 0x85da44d75aeb92469a38e) (n 4 (l 7 0x85dd75aeb92469a55538e) (l 8 0x99d858a55d75aeb92469a38e))) (n 1 (l 8 0xae285d691e8ea44902d7530c) (n 4 (l 8 0xae285d691e8e54c902efbd75) (l 9 0xee9ae299d858691e8e54c902d75)))) (n 11 (n 4 (l 8 0xbebb6485d683541d40cb238e) (n 47 (l 8 0xdd5074b64761683cb238e000) (n 1 (l 8 0xca9b6485d683d40df7aeb38e) (l 9 0xdd5a72d2b766b64858683d4038e)))) (n 41 (n 34 (l 8 0xd75d1d058691df7e8e0cc902) (n 52 (l 8 0x8586910cc902df738ee809a6) (n 58 (l 8 0x9a67616016910cc902d75aeb) (n 1 (l 8 0x85d6910cc902d40df7aeb38e) (l 9 0x99d8586910cc902d40df7aeb38e))))) (n 1 (n 0 (l 8 0xc8292dbeb85d6910ccdc438e) (l 9 0xd6fc8292dae285d691e8e0ccdc4)) (n 4 (n 0 (l 8 0x69154c0fbc8292dbeb85d38e) (l 9 0x69154c0fbd6fc8292dae285de8e)) (n 34 (n 3 (l 8 0xc8292dd75d1dbd8df7551e8e) (l 9 0xef7c8292dd75d1dbd8691e8e54c)) (n 47 (n 3 (l 8 0xc8292dd34761df755138ee80) (l 9 0xef7c8292dd3476169154c38ee80)) (n 3 (l 9 0xc8292dd2b766858df7551d40e8e) (l 10 0xef7c8292dd2b766858691d40e8e54c))))))))))))

private theorem c51 : P 918446621927299231 11 := chk_P d51 918446621927299231 11 (by decide +kernel)

private def d53 : Cert :=
  n 37 (n 54 (l 8 0xcb26efb28de079d696cc830b) (n 50 (l 8 0xeb72cc204d6f81a5ad8a875d) (n 8 (l 8 0xebade069bbf55adb2888b79d) (n 11 (l 7 0xcedde06966c4bf5b2879d) (n 26 (n 44 (l 7 0xcefebadc48a275d30c082) (l 8 0xd6fceda22ebadc475d30c082)) (l 9 0xd75bf3b6c6c4dfaa2279d80c582)))))) (n 54 (n 32 (n 50 (l 7 0xbeb388a2875d5962cb000) (l 8 0xba8b2b79dbdb388cc05962cb)) (n 46 (n 8 (n 27 (l 6 0xb2b79da695962cb000) (l 7 0xb2b91e761a695962cb000)) (n 27 (l 7 0xb2b79dcc0a6959638e2cb) (l 8 0xb2b91e761cc0a6959638e2cb))) (n 27 (l 8 0xb2ba2979d38830bdf7cc0596) (n 51 (l 7 0xb2ba2991e76169630b38e) (n 30 (n 8 (n 40 (l 6 0xbebdf78615962cb000) (l 7 0xb2bbe9df78615962cb000)) (n 40 (l 7 0xbeb30bdf786159638e000) (l 8 0xb2bbe930bdf786159638e000))) (n 40 (l 8 0xbeb85d69638830bdf7cb2000) (n 8 (n 41 (l 7 0xb2b85d696df79242cb000) (l 8 0xcacaef85d696df79242cb000)) (n 41 (l 8 0xb2b85d69630bdf792438e000) (l 9 0xcacaef85d69630bdf792438e000))))))))) (n 26 (n 51 (l 8 0xaeb8a8b3585de8e9022cca44) (n 34 (l 8 0xcacd6fa6d902137e8e20c75d) (n 41 (l 7 0x38830beb7035b2b0a485d) (n 44 (l 7 0x85d9022ccdc420ee80bef) (n 2 (l 8 0xbeb85dd40e8edc4b6da2830c) (n 58 (l 8 0xd75bebb6d92885d30c204cb2) (l 9 0xbebb6d92885ddc420e30bd40cb2))))))) (n 40 (n 51 (l 8 0x86075e30b096e8e6c4d75aeb) (n 2 (l 8 0xbebdc46e175ed40e8e80cb6d) (n 27 (l 8 0xebade030b38803579db56aeb) (l 9 0xde030be8e20403585d7b2bebb56)))) (n 50 (n 8 (l 8 0xbebd4088beb782485db560c3) (n 11 (l 8 0xbeb92085db56dc4d4038e0c3) (n 32 (n 0 (l 7 0xbebb5675d45138e1040c3) (l 8 0xd6fae2b56e8e75d4511040c3)) (n 0 (l 8 0xbeb85d924b56dc430345138e) (l 9 0xd6fae285d924b56e8edc4303451))))) (n 8 (n 34 (l 8 0xa6091bbeedfad6cb5675d0c3) (n 45 (l 7 0xde085bbeb75ed40e8b0c3) (n 47 (l 8 0x91e7618372cbe80b2c5960c3) (n 32 (l 8 0xb2b79dd40e8bbae6db5960c3) (n 58 (n 27 (l 7 0xd75b2b79dbaea695960c3) (l 8 0xd75b2b91e761baea695960c3)) (n 27 (l 8 0xdeeb2b79dd40a695962cb0c3) (l 9 0xdeeb2b91e761d40a695962cb0c3))))))) (n 45 (n 11 (l 8 0xdf78216c4beb75ed4038e0c3) (n 33 (l 8 0xbebd40e8edc430379e451082) (n 0 (l 8 0xbeb6c4de079d30345138e082) (l 9 0xd6fae26c4de079de8e303451082)))) (n 47 (n 11 (n 32 (l 7 0x79db2c59638e1040c3000) (l 8 0x91e761dc4b2c59638e0c3000)) (n 32 (l 8 0x79d880e8e582b2c4511040c3) (l 9 0x91e761096880e8edc4303b2c451))) (n 11 (n 32 (l 8 0xb2b79d6c4d40cc3bae59638e) (n 4 (l 8 0xb2b91e761d40cc3bae59638e) (n 51 (n 27 (l 7 0xd75b2b79dbaea6959638e) (l 8 0xd75b2b91e761baea6959638e)) (n 27 (l 8 0xdeeb2b79dd40a6959638e0c3) (l 9 0xdeeb2b91e761d40a6959638e0c3))))) (n 32 (n 0 (l 8 0xb2b79d6c4582bae45138e0c3) (l 9 0xd6cae279de8e6c4cc3582bae451)) (n 0 (n 4 (l 8 0xb2b91e761096bae30345138e) (n 36 (l 8 0xdeeb2b85d303a6959645138e) (l 9 0xdeeb2b79d85b303582a6945138e))) (n 55 (n 30 (l 8 0xd75b2b85b303582a6945138e) (l 9 0xd6cae291b85d096303a6945138e)) (n 27 (l 9 0xcc332ed6cae279de8e582a69451) (l 10 0xcc332ed6cae285d7a4096e8ea44451)))))))))))))

private theorem c53 : P 354934686113487133 11 := chk_P d53 354934686113487133 11 (by decide +kernel)

private def d55 : Cert :=
  n 55 (n 2 (l 8 0xbef6da7987748a8b2dd4530c) (n 30 (l 8 0xdb6d74b28bdbc30b5614b308) (n 44 (l 7 0xda2d1dbdb6963082c5c30) (l 9 0xdb5c9b696b7014b8a8d1dbd8308)))) (n 44 (n 11 (l 8 0xbdbcc8136d20c7175e696c30) (n 4 (l 8 0xcefc0259a80cc5d7a2eba1c7) (n 26 (l 8 0xc02ebada2d1d30c207befcc5) (n 2 (l 8 0xd3477180c7a2bdbcc5eba1c7) (n 51 (l 8 0xeb689e771320c306db5961c7) (n 12 (l 8 0xeb689e774bdbc305961c7145) (l 9 0xeb689e771d20bdb207c30596145))))))) (n 11 (n 26 (l 8 0xdb5bd8108cf2b70d1da28555) (n 4 (l 8 0xd75bf3c9e556b70c68763820) (n 45 (l 8 0xcb26d5798bf5763d20a28208) (n 29 (l 8 0xdb5c9bbd8556cc8c30a28820) (n 47 (l 8 0xc68d20c9e556db6c308e3208) (l 9 0xdb5c68d20c9b798556cc8c308e3)))))) (n 30 (n 45 (l 8 0xd75bdb144d20323202ebaa28) (n 53 (l 8 0xcc88e332011bc30096ebaa28) (n 4 (l 8 0xcefc688e3320c30096eba1c7) (l 9 0xeb6c68d20323bdbc30096207cc5)))) (n 49 (n 4 (l 8 0xcef8e2c02595efbeba8201c7) (l 9 0xeb6edb5560b08a3d20bd8207cc5)) (n 4 (n 22 (n 35 (n 7 (l 6 0xcefefbebac30a28820) (l 7 0xd6fcf2efbebac30a28820)) (n 7 (l 7 0xcefa2280cefbebac3075d) (l 8 0xd6fcf2a2280cefbebac3075d))) (n 35 (n 7 (l 7 0xcefc02efbebaa28820555) (n 51 (l 7 0xc02efbebad75a28820555) (l 8 0xd6fc82c2defbebaa28820555))) (n 7 (l 8 0xcefa2281a315c02efbeba75d) (n 51 (l 8 0xa2281a315c02efbebad7575d) (l 9 0xd6fc82c2da2281a315efbeba75d))))) (n 51 (n 26 (l 8 0xeb60b08a854cd47efb75d618) (l 9 0xeb6edb5560b08a83208ddd47618)) (n 2 (n 27 (l 8 0xd3476380c8a8b47d45eba618) (n 35 (l 8 0xd20bd8b47d45efbebaa28555) (l 9 0xa22d1d81abd8315b47d45efbeba))) (n 27 (n 45 (l 7 0xa228ddd20308d45eba618) (n 53 (l 8 0xa228dd820308ebac30618596) (n 12 (l 8 0xeb68a8d1dc306185961c7145) (l 9 0xeb68a88ddd20207c30618596145)))) (n 53 (n 12 (l 8 0xc2da2259aefbebacb275d618) (l 9 0xc2da2281a8dd595ec8ebacb2618)) (n 12 (l 9 0xeb6c87b708a8d1d59abd8efb145) (n 45 (n 35 (l 8 0xd20bd8ec8ebacb2a28555145) (l 9 0xa22d1d81abd8ec8ebacb2555145)) (n 26 (l 9 0xeb6ec81f28a8d1dbd8c30555145) (l 10 0xeb6ec81f28a88ddd20bd8595c30145)))))))))))))

private theorem c55 : P 936661918744058292 11 := chk_P d55 936661918744058292 11 (by decide +kernel)

private def d57 : Cert :=
  n 26 (n 4 (l 8 0xeba3b0cef0a402285d30c2c7) (n 11 (l 8 0x388c00df7cf4be9761db6924) (n 51 (l 8 0xeba3b00a4da285da6930c1c7) (l 9 0xeb68a1774030be90a4dc720c385)))) (n 4 (n 11 (l 8 0x86091e771bee0c3cc0c0e596) (n 48 (n 12 (l 7 0xcef8a285d7a4eba5961c7) (n 29 (l 7 0xcf3bee920eba8a25961c7) (n 30 (l 7 0xcf3bee860ebac715961c7) (l 8 0xcf3bee920862ebac715961c7)))) (n 12 (l 8 0xcef02285d7a4096e8e4511c7) (n 0 (l 8 0x86091e771bee0961c345138e) (n 29 (l 8 0xcf3bee920096e8e0c78a2451) (n 36 (l 8 0xcf3bee8a1e8e0c7c71596451) (l 9 0xcf3bee86089ee8e0c7582c71451))))))) (n 11 (n 51 (l 8 0x85b91e771829c0edb6bae596) (n 32 (l 8 0xc7175ebaebdb388d83c00596) (n 29 (l 7 0xdeebe96e4388d83c00596) (l 9 0xd2edf1be96e191e388d83c00596)))) (n 51 (n 2 (l 8 0xb8c829c5d7a285be8e4511c7) (n 32 (n 54 (l 7 0xc7175ec0ebae6db5961c7) (l 8 0xc5d7a2e8ec11bae6db5961c7)) (n 29 (l 8 0xe8ec11da291bb8ca695961c7) (n 34 (l 8 0xc7132e91be8ec11a695961c7) (n 12 (l 8 0xebad91c0e85b91ea695961c7) (n 14 (l 8 0x85b91ed91c71baea695961c7) (l 9 0xeb647085b91ec71baea695961c7))))))) (n 32 (n 48 (l 8 0xeb689e771baebdb207596145) (n 54 (l 8 0xc7175ebaebdb207385596000) (l 9 0xe8089e771baebdb5822113851c3))) (n 2 (n 29 (l 8 0xb8c0c7dfa022a69bdb385451) (n 46 (l 8 0xe8089e85b3851c3c71a69451) (n 34 (l 8 0xc4c0c7dfaa69bdb385d34451) (n 55 (l 8 0xbe96e1385303d3479e451000) (l 9 0xbe96e1c4c0c7385e80d3479e451))))) (n 3 (n 29 (l 8 0xebadeebe96e4022448385596) (n 14 (l 8 0xd2edf1be96e191e880596451) (n 27 (l 8 0xd2edf1e8089e448a69596145) (l 9 0xd2edf1be991ee808a1448596145)))) (n 8 (n 29 (l 8 0xebada2030deebe96e4596145) (n 34 (l 8 0xd2eebadf1be96e4c30596145) (l 9 0xeb6d2edf1030be96e191e596145))) (n 29 (l 9 0xeb6880c11be96e4b8cdc7385596) (n 34 (l 9 0xd2e331be96e4c11ebadc7385596) (n 46 (n 14 (l 8 0x85b91ed91c71a695961c7000) (n 0 (l 8 0x85b91ed91c71a695961c7145) (l 9 0xeb647085b91ec71a695961c7145))) (n 58 (l 9 0xbe96e191ec11c4cd345961c7145) (l 10 0xbe96e191ed91c4cdc7385c00d34596))))))))))))

private theorem c57 : P 350086801907669437 11 := chk_P d57 350086801907669437 11 (by decide +kernel)

private def d59 : Cert :=
  n 34 (n 2 (l 8 0xb69d75d1d6dbbd869114e0cc) (n 26 (l 7 0xd453b0ca9b64d1dbd820c) (l 9 0xc11388303175ca96e4d1dbd8b56))) (n 2 (n 47 (l 8 0xa1169ed347610cc385b6d000) (n 26 (l 8 0xd2bb6da68766858385d4030c) (l 9 0xd2bb6976679885ba110cc385d40))) (n 17 (n 47 (l 8 0xcb27a4d34761b56385303000) (n 29 (l 8 0xca96e4b56385303d40aeb618) (n 27 (l 8 0xd2b798a69b56385303d409a6) (l 9 0xd2bca97a4621b56385303d409a6)))) (n 47 (n 3 (l 8 0xcb27a4d34761b562c5388000) (n 30 (n 14 (l 7 0xdb6b5630bd34a28861000) (l 8 0xdb6b563082c5c00d34a28861)) (n 45 (n 5 (l 7 0xd34761308cb2a2869a000) (l 8 0xd3476138830bcb2a2869a000)) (n 14 (l 8 0xa24d3476169630bdb6cb2000) (l 9 0xa24d347616963082c5c00db6cb2))))) (n 3 (n 29 (l 8 0xca96e4b562c5388d40aeb618) (n 5 (n 27 (l 7 0xd2b798a69b569a6208000) (l 8 0xd2bca97a4621b569a6208000)) (n 27 (l 8 0xd2b798a69b56388d409a62cb) (l 9 0xd2bca97a4621b56388d409a62cb)))) (n 30 (n 45 (l 8 0x38e20c2c5d2b85bd40a289a6) (n 53 (l 8 0xa6885bc3038830baeb9a6596) (n 14 (l 8 0xd2ba6885b30bdb69a6596000) (l 9 0xd2ba6885b3082c5c00db69a6596)))) (n 45 (n 5 (l 8 0xd2b766cb26da858308a28000) (l 9 0xd2b766cb26da85838830bd40a28)) (n 27 (n 53 (l 8 0xa6899dc3038830baeb618596) (n 14 (l 8 0xd2ba6876630bdb6618596000) (l 9 0xd2ba687663082c5c00db6618596))) (n 53 (l 9 0xca9a2499d858696c3038830baeb) (n 14 (l 9 0xd2bca9766a2485869630bdb6000) (l 10 0xd2bca9766a248586963082c5c00db6))))))))))

private theorem c59 : P 33120959963748653 11 := chk_P d59 33120959963748653 11 (by decide +kernel)

private def d60 : Cert :=
  n 26 (n 4 (n 11 (l 8 0xd40cb2cedbeb92885dc0e555) (n 0 (l 8 0xbebb47c8292885d54cefb38e) (n 45 (l 8 0xd75beb8a885de8e54cc82efb) (n 2 (l 8 0xcf3beb8a885de8e54cd47efb) (n 34 (n 7 (l 7 0xeba3b0cef54cefb92475d) (l 8 0xd6fcf2eba3b054cefb92475d)) (l 9 0xd47cb3eba3b0beba2485d54cefb)))))) (n 11 (n 47 (l 8 0xdad928d34761388c00cb2555) (n 45 (l 8 0xd2b766858388d40cb2a28555) (l 9 0xdb5030388cf2d2b766a24858a55))) (n 51 (n 34 (l 8 0xeba3b0ee90a454cd4775d618) (n 2 (l 8 0xefba6899d858e8e54cd47aeb) (l 9 0xeb63b0ee9a2499d85854cd47aeb))) (n 34 (n 8 (l 8 0xc30b64d1dbd8cb2a55d45eba) (l 9 0xc2d902c87a7bd453bad1dbd854c)) (n 41 (l 9 0xeb6030d2b7660a4858385d4720c) (n 53 (l 9 0xec83ba0b2c2d92899d858315aeb) (n 2 (n 29 (l 8 0xaebbd854cb47385e80efba28) (l 9 0xd2bbe662154cb47385e80efba28)) (n 8 (n 29 (n 45 (l 7 0xaebbd8e80cb2a28555145) (l 8 0xeb6030a24aebbd8cb2555145)) (n 45 (l 8 0xd2bbe6621e80cb2a28555145) (l 9 0xeb6030d2bbe6a24621cb2555145))) (n 45 (n 29 (l 8 0xaebbd854c385e80efbcb2a28) (l 9 0xd2bbe662154c385e80efbcb2a28)) (n 14 (n 29 (l 8 0xa24aebbd854cc87efbdb6000) (l 9 0xd2bbe6a2462154cc87efbdb6000)) (n 29 (l 9 0xeb6030a24aebbd854cc87efb145) (l 10 0xeb6030d2bbe6a2462154cc87efb145)))))))))))) (n 34 (n 8 (n 45 (l 8 0x820d1dbd8cb26d5d45eba0c3) (n 47 (l 7 0xd1dc72824595c03eba145) (n 50 (l 7 0x920d1d595d45c03eba618) (l 9 0xc5dd2e82991b556d45c03eba618)))) (n 45 (l 9 0xbdb604d453baec3320d1d551c82) (n 50 (n 52 (l 8 0xbd8c11efb0cc556eba385924) (n 3 (l 8 0xd75bd81443ba92059655175d) (n 5 (l 8 0xbd8c1192480c556efbeba75d) (l 9 0xd6fe8ec1192480c556604efb75d)))) (n 47 (n 3 (l 7 0xeba385134771824096551) (n 2 (l 8 0xd3477180c1053ba551efb1c7) (l 9 0xe8e144d1dc4c824c11556efb1c7))) (n 52 (n 21 (l 8 0xc300a4efb0c7eba385c71618) (l 9 0xee96e4096c11c4c0c7eba385618)) (n 3 (l 9 0xe8e175a60c5d91b118096551bae) (n 21 (l 9 0xe8e173c02920c5d118d47efbbae) (n 4 (l 9 0xb8c824c5d096e8ec11d47efbcf3) (n 2 (l 9 0xe8e173b8c829c5dedbd47618451) (n 5 (n 12 (l 8 0xee96e4c11eba75d6185961c7) (n 27 (l 8 0xa60c5dc11ebabae6185961c7) (l 9 0xee9824c5dc11ebabae6185961c7))) (n 12 (l 9 0xee96e4e8ec11d47cf375d618596) (n 14 (n 27 (l 8 0xa60c5dd47cf3bae618596451) (l 9 0xee9824c5dd47cf3bae618596451)) (n 27 (l 9 0xa60c5dc11d47ebacf3bae618596) (l 10 0xee9824c5dc11d47ebacf3bae618596)))))))))))))) (n 41 (n 2 (n 29 (n 0 (l 7 0xb8c0c7385aeb6db618451) (n 3 (l 7 0xe8e175baeaeb6db618451) (l 8 0xe8e173b8cd47aeb6db618451))) (n 53 (l 8 0xcc332e79885be8eaeb9a6451) (n 51 (l 8 0xb8cc6b79885be8e9a64511c7) (n 12 (l 8 0xd2b79885b385e809a64511c7) (l 9 0xc6bd2e79885b3851c3e809a6451))))) (n 53 (n 8 (n 29 (l 7 0x91be8bc03baeaeb618596) (n 24 (l 7 0x91be8bc03baeaeb9a6596) (l 8 0x85b91ee8bc03baeaeb9a6596))) (n 3 (n 29 (l 7 0x91b44be8ebaeaeb618596) (n 11 (n 24 (l 6 0x91bbaeaeb9a659638e) (l 7 0x85b91ebaeaeb9a659638e)) (n 24 (l 7 0x91be8ebaeaeb9a6596451) (l 8 0x85b91ee8ebaeaeb9a6596451)))) (n 11 (n 29 (l 7 0x91bc0ecf3baeaeb618596) (n 24 (l 7 0x91bc0ecf3baeaeb9a6596) (l 8 0x85b91ec0ecf3baeaeb9a6596))) (n 29 (l 8 0x91be8ec11b8ccf3aeb618596) (n 14 (n 24 (l 7 0x91bb8ccf3aeb9a6596451) (l 8 0x85b91eb8ccf3aeb9a6596451)) (n 24 (l 8 0x91bc11b8cebacf3aeb9a6596) (l 9 0x85b91ec11b8cebacf3aeb9a6596))))))) (n 3 (n 29 (n 11 (l 7 0x91b388baeaeb618596000) (l 8 0x91b448385e80baeaeb618596)) (n 11 (n 24 (l 7 0xc6bd2e91b3889a6596000) (l 8 0xc6bd2e85b91e3889a6596000)) (n 14 (n 24 (l 7 0xc6bd2e91b9a6596451000) (l 8 0xc6bd2e85b91e9a6596451000)) (n 24 (l 8 0xc6bd2e91b448e809a6596145) (l 9 0xc6bd2e85b91e448e809a6596145))))) (n 8 (n 29 (l 8 0xeb603091b2c5baeaeb618596) (n 58 (n 24 (l 7 0xc6bd2e91bc309a6596145) (l 8 0xc6bd2e85b91ec309a6596145)) (n 24 (l 8 0xc6bd2e91b2c5c00db69a6596) (l 9 0xc6bd2e85b91e2c5c00db69a6596)))) (n 11 (n 29 (l 8 0x91bcc0c0edb6baeaeb618596) (n 52 (n 24 (l 7 0x91b38ec00db6c719a6596) (l 8 0x85b91e38ec00db6c719a6596)) (n 0 (n 24 (l 7 0xc6b91bdb6bae9a659638e) (l 8 0xc6b85b91edb6bae9a659638e)) (n 24 (l 8 0xc6b91bc0edb6cf3bae9a6596) (l 9 0xc6b85b91ec0edb6cf3bae9a6596))))) (n 29 (n 0 (l 8 0x91bd91b8c385aeb6185961c7) (n 14 (l 8 0x91bd91b8ccf3aeb6185961c7) (l 9 0xeb647091bb8ccc5aeb6185961c7))) (n 0 (n 12 (n 24 (l 7 0xd2b91bd913859a65961c7) (l 8 0xd2b85b91ed913859a65961c7)) (n 24 (l 8 0xc6bd2e91bd913859a65961c7) (l 9 0xc6bd2e85b91ed913859a65961c7))) (n 14 (n 52 (l 8 0x9246e1798d91c4c9a65961c7) (n 12 (n 24 (l 7 0x91bd91cf3aeb9a65961c7) (l 8 0x85b91ed91cf3aeb9a65961c7)) (n 24 (l 8 0xc6b91bd91cf3bae9a65961c7) (l 9 0xc6b85b91ed91cf3bae9a65961c7)))) (n 52 (n 17 (n 24 (l 7 0x91bc4ceba9a65961c7145) (l 8 0x85b91ec4ceba9a65961c7145)) (n 24 (l 8 0xeb691bc4cc309a65961c7145) (l 9 0xeb685b91ec4cc309a65961c7145))) (n 12 (n 17 (n 24 (l 7 0x91bcc5ebaaeb9a65961c7) (l 8 0x85b91ecc5ebaaeb9a65961c7)) (n 24 (l 8 0xeb691bcc5c30aeb9a65961c7) (l 9 0xeb685b91ecc5c30aeb9a65961c7))) (n 17 (n 24 (l 8 0xc6b91bcc5ebabae9a65961c7) (l 9 0xc6b85b91ecc5ebabae9a65961c7)) (n 24 (l 9 0xeb6c6b91bcc5c30bae9a65961c7) (l 10 0xeb6c6b85b91ecc5c30bae9a65961c7))))))))))))) (n 8 (n 29 (n 45 (n 47 (l 6 0x2c5a03e80cb2820555) (n 0 (l 7 0xcb26d52c5a03aeb820618) (l 8 0xe8b175cb26d5a03aeb820618))) (n 47 (l 7 0xeb60300e89205952c5cb2) (n 0 (l 8 0xd83a2ec9b9205562c5aeb618) (n 3 (l 8 0xe8b175baec9b920556aeb618) (n 27 (n 5 (l 7 0xeb6ba8c30aeb820618596) (l 8 0xdb5ba8e8bc30aeb820618596)) (n 5 (l 8 0xeb6cb2ba8920595c30aeb618) (l 9 0xdb5cb2ba8920595e8bc30aeb618))))))) (n 36 (n 53 (l 7 0xcae858595e8bc03aeb9a6) (n 47 (l 8 0xebad83c00cb15952c5d34861) (n 58 (l 8 0xd34bb2c6b858595c039a6145) (l 9 0xd34bb2c6b8585952c5d83c009a6)))) (n 47 (n 45 (l 8 0xd34821cb27952c5a03e808e3) (n 3 (l 8 0xd34821c71c9e5562c5e808e3) (l 9 0xeb6030c68d34821c9e5562c58e3))) (n 45 (n 27 (l 8 0xeba2c5d40d2b826798a038e3) (n 30 (l 8 0xeba2c5d40d2b9a6821a038e3) (n 32 (n 0 (l 7 0x2c5a03cb2aeb8e3618555) (l 8 0xe8b175a03cb2aeb8e3618555)) (n 53 (l 8 0x858e8ba03cb2aeb9a68e3555) (l 9 0xd2b8582c5a03e80cb29a68e3555))))) (n 53 (n 21 (l 8 0xcb2ba80f09a0858e8baeb8e3) (n 33 (l 8 0xc03a2ec9ee8baeb9a68e3596) (l 9 0xc03a2e9a0c9b798e8baeb8e3596))) (n 50 (l 9 0xeb6030d2b0e88268585952c58e3) (n 3 (l 9 0xc6bd2e82679885b5562c5e808e3) (n 21 (l 9 0xd34af1ba8eb60308268582c58e3) (n 32 (l 9 0xeb6030ba8c6b7982c58e36db596) (n 58 (n 24 (n 40 (l 7 0xd2bc309a68e36db596145) (l 8 0xc6bd2ec309a68e36db596145)) (n 40 (l 8 0xd2b85bc309a68e379e596145) (l 9 0xc6bd2e85bc309a68e379e596145))) (n 24 (n 40 (l 8 0xd2b2c5c00db69a68e36db596) (l 9 0xc6bd2e2c5c00db69a68e36db596)) (n 40 (l 9 0xd2b85b2c5c00db69a68e379e596) (l 10 0xc6bd2e85b2c5c00db69a68e379e596))))))))))))) (n 45 (n 11 (n 27 (l 7 0xd2b826763798a03d4038e) (n 29 (l 8 0xbeb604a03d40cb282055538e) (n 24 (l 8 0xd2b826a03d40cb28e355538e) (n 52 (l 8 0xbe6cb2795a038e386138e000) (l 9 0xbeb860cb2795984a03d408e338e))))) (n 27 (n 29 (n 0 (l 7 0x820303a11385aeb618082) (l 8 0xe8e175820303a11aeb618082)) (n 12 (l 8 0xeba385d40d2b798a119a6082) (n 52 (l 8 0x798385451a03e809a68e3082) (n 0 (l 8 0x9a0798385451a03aeb8e3082) (l 9 0xe8e1759a0798451a03aeb8e3082))))) (n 29 (n 3 (l 8 0xeba385d40118beb551c82820) (n 5 (l 8 0xa28455320aebbd8c82e80efb) (l 9 0xbeba28455320d40e8e604c82efb))) (n 4 (l 9 0xede551a03beb323821d40e8ec82) (n 12 (l 9 0xeba385d40d2bbe6ede621a11c82) (n 30 (n 53 (l 8 0x9a6821e8e451a03aeb8e3082) (l 9 0xd2bbe6821385451a03e808e3082)) (n 47 (l 9 0xefb0e8d34821455385c82e808e3) (n 32 (n 0 (l 8 0xefb0e8455385c82aeb8e3618) (l 9 0xe8e175efb0e8455c82aeb8e3618)) (n 53 (l 9 0xefb0e8858455e8ec82aeb9a68e3) (l 10 0xd2befb0e8858455385c82e809a68e3)))))))))) (n 3 (n 27 (n 29 (n 11 (l 7 0xd40baeaeb82061859638e) (n 0 (l 7 0x385582baeaeb820618451) (l 8 0xe8e175582baeaeb820618451))) (n 11 (l 8 0xc6bd2e826798d408e359638e) (n 52 (l 8 0x798385582e80c719a68e3451) (n 53 (l 8 0x9a0798e8e582baeaeb8e3451) (l 9 0xc6b9a0798385582e80bae8e3451))))) (n 29 (l 9 0xe8e2c5455582d40cae118beb920) (n 47 (l 9 0x5822d155ecb1923821d0414ee80) (n 52 (l 9 0x5822d155ecb192362114ee809a6) (n 2 (n 4 (l 8 0xc6b86079e551d40e8ebae8e3) (n 53 (l 8 0x9a682161e551e8ebaeaeb8e3) (l 9 0xc6b9a682161e551385e80bae8e3))) (n 5 (l 9 0xc6bbaec9e621826923596551e80) (l 10 0x86098461ecaec6b92355644bd40e8e))))))) (n 11 (n 47 (l 9 0xc68c9e92377482113655638ec00) (n 52 (n 27 (l 8 0xc6879838ec00db69a68e3596) (l 9 0xc68c9e92362155638ec00db69a6)) (n 27 (l 9 0xdb5033ba8c6b7639a0798c0e596) (n 29 (l 9 0xdb6d40cf2ba8920118595c0eaeb) (n 30 (l 9 0xdb5033ba8c6b126821c0e8e3596) (l 10 0x9a0858136d40cf2ba8c6b923595c0e)))))) (n 27 (n 52 (n 48 (l 8 0xeb6c683237989a65961c7145) (l 9 0xd91a31323798096385e809a61c7)) (n 49 (n 48 (l 8 0xeb69a0798cc5bae8e35961c7) (n 54 (l 8 0x9a0798385cc0bae8e35961c7) (n 0 (l 8 0x9a0798385582bae8e34511c7) (l 9 0xe8e1739a0798582bae8e34511c7)))) (n 0 (n 12 (l 8 0xdb646899d798096385aeb1c7) (l 9 0xd91a2e8dd9a0798096385aeb1c7)) (n 54 (n 12 (l 8 0xcc53b099d798aeba285961c7) (l 9 0xcc53b0ba88dd9a0798aeb5961c7)) (n 5 (n 12 (l 8 0xc3046899d798096ebaaeb1c7) (l 9 0xc11a2e8dd9a0798096ebaaeb1c7)) (n 12 (l 9 0xeba3b046899d798096d47cf3aeb) (l 10 0xe8ec11a2e8dd9a0798096d47cf3aeb))))))) (n 52 (n 2 (l 9 0xede551a31be6323621385e801c7) (n 30 (n 14 (l 8 0xd91a31be63238615961c7000) (n 17 (l 8 0xbe6c71323e808615961c7145) (l 9 0xeb6030c68be63238615961c7145))) (n 17 (l 9 0xbe6c4c8e4621c87385e80efb596) (n 12 (l 9 0xeb6030be6a24621c87385efb596) (l 10 0xeb6030c68be6923621595c87385efb))))) (n 30 (n 53 (l 9 0xe8ec11a2e323821096984cf3aeb) (n 12 (n 48 (l 8 0xeb6cc5126beba288615961c7) (l 9 0x385cc0eb6126beb4680968611c7)) (n 47 (l 9 0xe8e144d91c00a318600968e31c7) (n 48 (l 9 0xeb6ba8c6bcc51268218e35961c7) (n 54 (l 9 0xba8c6b9a6821385cc08e35961c7) (n 5 (l 9 0xc6b9a6821baea11582e808e31c7) (l 10 0xc6b860baea11cc0e8e9845828e31c7))))))) (n 47 (n 2 (n 12 (l 7 0x85da1138e144e80efb1c7) (l 9 0xc6876386045538e144e80efb1c7)) (n 12 (l 9 0xe8e144d91c00a2485dc87efb596) (n 17 (l 9 0x923821771c8738e144e80efb596) (n 14 (l 9 0xc71a248dd860595c87d84efb000) (l 10 0xc71a248dd860eb6030595c87105efb))))) (n 49 (n 2 (n 4 (l 8 0x860551cc0e8eefbbae8e31c7) (n 0 (l 8 0x9a0858551385efbbae8e31c7) (l 9 0xe8e1739a0858551efbbae8e31c7))) (n 4 (l 9 0x923821cc0e8ec11556efbbae1c7) (n 0 (l 9 0x9a0923858d91556385efbbae1c7) (n 14 (l 9 0x9a0923858d91556efbcf3bae1c7) (l 10 0xeb64709a0923858556cc5efbbae1c7))))) (n 2 (n 5 (n 12 (l 7 0x99d858a11e80efbaeb1c7) (l 9 0xba88dd9a0858455e80efbaeb1c7)) (n 12 (l 9 0x9a6761604a11cc0e8ed47efbaeb) (n 0 (n 29 (l 8 0xba8455604efbaeb82038e1c7) (n 4 (l 8 0xba8860455efbaeb8e338e1c7) (l 9 0xba89a0858455efbaeb8e338e1c7))) (n 29 (l 9 0xba8455e8ed47604efbcf3aeb820) (n 4 (l 9 0xba8860455e8ed47efbcf3aeb8e3) (l 10 0xba89a0858455e8ed47efbcf3aeb8e3)))))) (n 0 (n 4 (n 12 (l 8 0x85d924a11c87efbaeb59638e) (n 36 (l 8 0x85d596551baec87efbaeb38e) (l 9 0x8dd860baea11556c87efbaeb38e))) (n 12 (l 9 0xd91a2499d858c87385efbaeb596) (n 17 (n 29 (l 8 0x920baec87385efbaeb618596) (l 9 0x9a0923858baec87385efbaeb596)) (n 29 (l 9 0xba8920595c87385efbdb6aeb618) (l 10 0xba89a0923858595c87385efbdb6aeb))))) (n 4 (n 12 (l 9 0xd47cb3e8ec11a2485defbaeb596) (n 17 (n 50 (l 8 0x8e392085de8eefbd75aeb596) (n 29 (l 8 0x920e8ed47efbcf3baeaeb596) (l 9 0x923821e8ed47efbcf3baeaeb596))) (n 36 (l 9 0xeba3b0d47cf3cae85d595efbaeb) (l 10 0xd47cb3eba3b0ba88dd860595efbaeb)))) (n 12 (n 5 (l 9 0xeb6470a2499d858c87efbaeb596) (n 17 (l 9 0xd47cb399d858e8eefbaeb924596) (l 10 0xeb6d47cb33b0a2499d858efbaeb596))) (n 17 (n 5 (n 29 (l 8 0x920baec87efbebaaeb618596) (l 9 0x9a0923858baec87efbebaaeb596)) (n 29 (l 9 0xd47cf3cae920e8eefbaeb618596) (l 10 0xd47cf3cae9a0923858e8eefbaeb596))) (n 5 (n 29 (l 9 0xeb6ba8920595c87efbc30aeb618) (l 10 0xeb6ba89a0923858595c87efbc30aeb)) (n 29 (l 10 0xeb6d47cb33b0ba8920595efbaeb618) (l 11 0xeb6d47cb33b0ba89a0923858595efbaeb)))))))))))))))))))

private theorem c60 : P 900697245586971069 12 := chk_P d60 900697245586971069 12 (by decide +kernel)

private theorem c58 : P 936726042605935037 12 :=
  P_step 936726042605935037 55 11 33120959963748653 900697245586971069 (by decide +kernel) (by decide +kernel) c59 c60

private theorem c56 : P 936743634791979453 12 :=
  P_step 936743634791979453 44 11 350086801907669437 936726042605935037 (by decide +kernel) (by decide +kernel) c57 c58

private theorem c54 : P 936743772230932925 12 :=
  P_step 936743772230932925 37 11 936661918744058292 936743634791979453 (by decide +kernel) (by decide +kernel) c55 c56

private theorem c52 : P 936743772230932927 12 :=
  P_step 936743772230932927 1 11 354934686113487133 936743772230932925 (by decide +kernel) (by decide +kernel) c53 c54

private theorem c50 : P 936743774378416575 12 :=
  P_step 936743774378416575 31 11 918446621927299231 936743772230932927 (by decide +kernel) (by decide +kernel) c51 c52

private def d63 : Cert :=
  n 3 (n 5 (n 46 (l 6 0xc6b92399208871ce80) (n 2 (l 7 0xd34aef992c6d71ce808e3) (n 43 (l 7 0xb6d92399271ce80cb2208) (l 8 0xd129afcb2c6d92371ce80208)))) (n 52 (l 8 0xcb1be6b648df20e08b71ce80) (n 2 (l 8 0xc71b6ebeb8dfd40e9c392984) (n 47 (l 8 0xcb1b648df48e20471c2cbe80) (n 49 (l 8 0x48e98421f8e471c2cbe80bae) (n 58 (l 7 0xcaeb648df204992d75aeb) (n 8 (l 8 0xcb2bad923992d40aeb71c2cb) (l 9 0xcaeb648df48e984d40aeb71c2cb)))))))) (n 8 (n 46 (l 7 0xeb6d40c1c2c5c6b923992) (n 49 (l 7 0xeb6730d129af9230172c5) (n 53 (l 8 0xb6d928c1c8daad7992e8bcb2) (n 58 (l 8 0xd129afc2d9288daad7cb2145) (n 36 (n 43 (l 7 0x9922c571cc00db6cb269a) (l 8 0xd129afc1c0172c5db6cb269a)) (n 43 (l 8 0xdad8da9922c571cc00cb2a28) (l 9 0xd129afdadc1c8da0172c5cb2a28))))))) (n 45 (n 5 (n 43 (l 7 0x8da992c8271ce80efba28) (l 8 0xd129afe9c8da017c82efba28)) (n 52 (l 8 0xecb0b2be6a1f38e5c0e9c8da) (n 58 (l 8 0xd6fa1f8daad7492984c82efb) (n 23 (l 8 0xecb0b2d6fa1f8da49298471c) (l 9 0xecb0b2beba1f8da48e984d4071c))))) (n 53 (n 2 (n 14 (n 26 (l 6 0xa1f984efbcf3aeb71c) (l 7 0xba87e3984efbcf3aeb71c)) (n 46 (l 7 0x8dfe9c492984efbcf3aeb) (l 8 0xa1fe9c8daad7492984efbcf3))) (n 14 (l 8 0xa248dfb9acb3ecb984aeb71c) (n 46 (l 8 0xecbe9cc1f8e4492984cf3aeb) (l 9 0xcf2ecbe9cc1fa248daad7492984)))) (n 46 (n 5 (l 8 0xebad82c00c6b923992707efb) (n 48 (l 8 0xc6b923ebad84992efb2c7cf3) (l 9 0xeb63929847e39027072fb033c6b))) (n 2 (n 5 (l 8 0xd129afad703ac686a3707efb) (n 43 (l 8 0xeba033a1f8da392707984efb) (n 0 (l 8 0xc71a1f8dad049af48e707efb) (n 14 (l 8 0xc71a1f8dad34cef984707efb) (n 38 (l 8 0xc71a1f8dad33eba707efb5d7) (n 52 (l 8 0xc71a1f8daeba707efbbef5d7) (n 26 (l 8 0xcefa1feba707efb5d7492104) (l 9 0xcefc687e3eba707efb5d7492104)))))))) (n 5 (n 43 (l 8 0x71cc00eb61f2a248da992efb) (n 0 (l 8 0xa248dac72d129af1dcefbdb6) (n 28 (l 8 0xa248dac72d129afefbdb65d7) (n 49 (l 8 0xeb6d129af923efbc305d71c7) (l 9 0xeb6d129afa248dac87efbc305d7))))) (n 58 (n 43 (l 8 0xc1fa248dacf3c87492984efb) (n 31 (l 8 0xcefd12984c5ac87efb9245d7) (n 38 (l 8 0xc71a248dad33c87efbc305d7) (n 49 (l 8 0xcef923492d04efbc305d71c7) (l 9 0xcefa248dac87492d04efbc305d7))))) (n 31 (n 43 (l 8 0xecbcb21dc48e984cc092469a) (l 9 0xd049af48e5c0cf2ecb1dcc5a924)) (n 43 (l 9 0xecbcb21dccc0c0e4a6136a248da) (n 51 (l 9 0xc71a248daefb2c7730d84992397) (l 10 0xa248dac721dcc0e5c02fb4b41369af)))))))))))

private theorem c63 : P 900695017155479997 11 := chk_P d63 900695017155479997 11 (by decide +kernel)

private def d65 : Cert :=
  n 3 (n 58 (l 8 0xcb20881057e092dc5d8e2d12) (n 2 (l 8 0xd207e375c48e144c6d880aaa) (n 35 (n 4 (l 7 0xcb2c6d81c48eaaa2cb000) (l 8 0xcb2c6d81cd122c5388aaa000)) (n 5 (l 8 0xcb2c5d72092ab67d12880208) (n 32 (l 8 0xb67cb2c5d48e2042cb880aaa) (l 9 0xcb1aa4b6748ed0421f75c2cb880)))))) (n 31 (n 58 (n 49 (l 7 0x492d04902efb8a25d71c7) (n 52 (l 7 0xcb21ed902efb8a269a5d7) (n 2 (l 7 0x757b47efb8a269a492104) (l 8 0xc87b64757efb8a269a492104)))) (n 2 (n 29 (l 7 0x48eb47880efbaaa69a104) (l 8 0xb47722c5a017392d04efbaaa)) (n 7 (l 8 0xaa48805ddc5a392d04efb9e7) (n 29 (l 8 0xaa4b6748eecb880cb269a104) (l 9 0xaa4b67ecb89ccb2c5a017392d04))))) (n 2 (n 28 (n 14 (l 7 0xb6dc686a3d04efbaaa000) (l 8 0xb6dc686a3d121055c0efbaaa)) (n 14 (l 8 0xc687636a0b47d04880efbaaa) (n 0 (l 8 0xc687636a0d12b47105efbaaa) (n 29 (l 8 0xeaaa2281ab47144efb965492) (n 26 (l 8 0xeaaa22d12b47105efb9655d7) (l 9 0xeaac688a3817d12b47105efb965)))))) (n 14 (n 34 (l 7 0xaa4c87b6781ac5dd04efb) (n 36 (l 8 0xdb613475cecb1f2c5a9e7000) (n 49 (l 7 0xecb1dc8341369e3aaa000) (n 7 (l 8 0xd3476381a1369e8efbaaa000) (n 29 (l 8 0xb6d9e881aecbd84cb2aaa000) (l 9 0xd04dad9e88da81cecbcb2aaa000)))))) (n 28 (n 4 (l 8 0xb6d9e88dac7292aecb5c0492) (l 9 0xdad9e88dac7292ad12ec82c55c0)) (n 36 (n 11 (l 8 0xc005ddcb2c5ad12db61089e7) (l 9 0xec81f2da2030ea75ddc5ad12105)) (n 0 (n 49 (l 8 0xefb2072c51369e3820d12aaa) (n 4 (l 8 0xecbcb21ed9e881a8ddaaa492) (l 9 0xdadec81f29e881a8ddd122c5aaa))) (n 11 (n 49 (l 7 0xc2a9e3817d12db6108965) (n 52 (l 8 0xdadc2a9e88dacb29655d7208) (n 35 (l 8 0xdadc2a817108cb2a28965492) (l 9 0xdadc2a9e875781a108cb2965492)))) (n 45 (n 52 (l 8 0xeaaa228daec8cb29655d7145) (n 35 (l 8 0xeaa817ec8105cb2a28965492) (l 9 0xeaaa2275781aec8105cb2965492))) (n 4 (n 35 (l 8 0xebaab0c68817c87efb965492) (n 49 (l 8 0xc2aea7817efb9658a24921c7) (l 9 0xc2aea7a2275781ac87efb965492))) (n 29 (n 58 (l 8 0xec81f2a2281ac30965492145) (l 9 0xec81f2c2ada2a2781a965492145)) (n 26 (n 58 (l 8 0xec81f2a22d12c309655d7145) (l 9 0xec81f2c2ada2a27d129655d7145)) (n 34 (l 9 0xefb207cb1c2aea7817d12965145) (l 10 0xeb6ec81f2ab0c689e3817d12965145)))))))))))))

private theorem c65 : P 889220948136577469 11 := chk_P d65 889220948136577469 11 (by decide +kernel)

private def d67 : Cert :=
  n 3 (n 58 (l 8 0xc6dc8d9238a60887c561828a) (n 2 (l 8 0xc6daa67188e37c534d38a880) (n 34 (l 8 0xc71c8d92ab672087c538a618) (n 14 (l 8 0xb6d9e6aa4c728df7182cb000) (n 36 (l 7 0xcb19e671828a2c57c8000) (l 9 0xc6daa69e3718c8d28a2c57c8000)))))) (n 14 (n 34 (l 8 0xcb21ed9c292ac5aefb7df618) (n 2 (l 8 0xc71a1f8daaa6b47718efb000) (n 45 (l 7 0xaa6a1f8da718ecbcb2000) (l 9 0xaa69e8923c5ac872fb7f6718000)))) (n 2 (n 28 (l 8 0xb6dc68aa66a3ecd7c55c028a) (n 0 (l 8 0xc68aa66a3ecdb477c561828a) (n 31 (l 7 0xeaa9a2c5a617ecdb4728a) (n 34 (l 8 0xeaac5a617ecdb4796528a145) (l 9 0xeaac689a56a3617ecdb4728a145))))) (n 31 (n 11 (l 7 0xb6d9e6aa4372c5a7185c0) (n 28 (l 8 0xb6d9e6aa4efb372c5a5c028a) (l 9 0xeaa9e6b648801f237bc5a5d828a))) (n 34 (n 45 (l 8 0xeaa617c8dec896569a28a145) (n 13 (l 8 0xc2aea7c5a61720796528a145) (l 9 0xec81f2c2aea7925c5a61728a145))) (n 36 (n 11 (l 8 0xc307185c09e6cb2c5adb6208) (n 28 (l 8 0x9e6cb2c5aec85c0db628a145) (l 9 0xeb6ec81f20309e6c5a5d828a145))) (n 58 (n 49 (l 8 0x9a5617ecd207c308e328a145) (n 7 (l 8 0x9a58da617ecdc30a2828a145) (l 9 0xc2d9a58da617c8dec8a2828a145))) (n 7 (n 0 (n 39 (l 7 0xc5aecddb6aaa61828a145) (l 8 0xc68aa66a3ecddb661828a145)) (n 38 (l 8 0xc686a3617ecddb6c3028a145) (n 26 (l 8 0xc2aa27617ecddb696528a145) (l 9 0xc2ac689e3617ecddb696528a145)))) (n 39 (n 0 (l 8 0xc5a718c8dec828a2c5db6aaa) (l 9 0xc2a725c5a617c8dec828a2c5db6)) (n 48 (l 9 0xc689a56a3617c8dec828a2c5db6) (n 49 (n 11 (l 8 0x9657185c09aadb68e334d208) (n 37 (l 8 0x61734dec8db6aaa8e328a145) (l 9 0xaa671834dec85c0db68e328a145))) (n 11 (l 9 0x9657185c0dad9aa8dac8da28208) (n 37 (l 9 0xdad8da617c8dec8aaaa2828a145) (l 10 0xdadaa68da718c8dec85c0a2828a145)))))))))))))

private theorem c67 : P 884717618571799981 11 := chk_P d67 884717618571799981 11 (by decide +kernel)

private def d68 : Cert :=
  n 3 (n 58 (n 4 (l 8 0xcb2bad902ae281f8ddc75492) (n 36 (l 8 0xc71ae299dcae498d457c828a) (n 49 (l 8 0x8e29a04987c5202bae34d28a) (n 31 (l 8 0xbadae299d49834dc82d7528a) (l 9 0xbadae28dd9a0498c8d088d4528a))))) (n 5 (n 36 (l 8 0xc6b9e675c612cae88028a208) (n 38 (l 8 0xbadc6b718c8d0888e328a000) (n 28 (n 39 (l 7 0xbaac71c8d49228a208000) (n 50 (l 7 0xaeab6d8e349228a208000) (n 42 (l 7 0xc6d2028e349234d28a000) (l 8 0xbadc6b2028e349234d28a000)))) (n 39 (l 8 0xbaac5d612c8d88082028a208) (n 49 (l 8 0xbaa6122028e388082034d28a) (l 9 0xbadaab8dd612c8d08888082028a)))))) (n 36 (n 34 (l 8 0x61848e284caed6721fe79c5d) (n 49 (l 8 0x48e9e798421f61c28bbae000) (n 4 (l 8 0xcaeae775c48ed40e797df2cb) (l 9 0xcaeae799d71848e21f28bd40e79)))) (n 38 (n 49 (l 8 0x8df718e382022ca38dbae000) (n 2 (l 8 0xbad8df71834d38ad40e38aeb) (n 8 (l 8 0xbad718c8d2cad40e79aeb8e3) (l 9 0xe32bad8df71834e28bd40e79aeb)))) (n 49 (n 8 (l 7 0xbaa9e381c6122ca88034d) (n 34 (l 7 0x61238d10abaa81f9c2e38) (n 4 (l 8 0xbaa9e78df81c48e08be38000) (l 9 0xbaa8df81c6129c22ca38de38000)))) (n 2 (n 28 (l 8 0xbadaab8df34d10a392d40e38) (n 4 (l 8 0xd75aab880bad81f8dd48ee38) (n 14 (l 8 0xd75aab880bad81f8dde38618) (n 34 (l 8 0xd6abad81f612e3875d34d28a) (l 9 0xbadaab81f8dd612d40e3834d28a))))) (n 34 (n 4 (l 8 0xd75aaeb67cb881f48ee7975d) (n 14 (l 8 0xd75aaeb67cb881fe7975d618) (n 46 (l 8 0xd67e087e0612e7975d34d28a) (l 9 0xb67d6ae087e0612c8de7975d28a)))) (n 4 (n 39 (l 8 0xe32baa81f71d48ee792cb000) (n 42 (n 28 (l 7 0xe328df48ee79b6d2cb000) (l 8 0xe3281f8dd48ee79b6d2cb000)) (n 28 (l 8 0xe32bad8df48ed40e79aeb2cb) (l 9 0xe32bad81f8dd48ed40e79aeb2cb)))) (n 14 (n 39 (l 8 0xe32baa81f75d718e792cb000) (l 9 0xe32badaab81f8dd718d40e792cb)) (n 39 (l 9 0xbaae087e071d612c8d2cae79000) (n 28 (l 9 0xbadaabe087e3c8d2cad40e79492) (l 10 0xbadaabe087e08dd612c8d2cad40e79)))))))))))) (n 14 (n 34 (n 45 (l 8 0xe42cb8d6a7df81a604efb75d) (n 50 (l 8 0xd67aa47df81a604efbe7975d) (n 36 (l 8 0xe47d67b9ac5d604efbcf37df) (n 49 (l 8 0xcf3aae81f6049c2efbe381c7) (n 42 (l 8 0x7df81a9c2e47604efbe3875d) (n 2 (l 8 0xb9a81fd47604efbe38cf375d) (l 9 0xe47d67b9a81f604efbe38cf375d))))))) (n 49 (n 36 (l 7 0xecb1dc6049a7d9fcc0bae) (n 38 (l 8 0x8dfd82efb2c7718cc0e38bae) (l 9 0xd829e37e01187072fbbaacc0e38))) (n 36 (n 7 (l 7 0xae7d9f99db9a118cc0efb) (n 4 (l 8 0xd40cf29eb75cb9aecbe797df) (l 9 0xd40cf29ebd9f99db9a718ecbe79))) (n 39 (l 9 0xecb1f9cb8d9f81abaa11871dcc0) (n 7 (n 31 (l 8 0xaea99db9a118cc0efbe38082) (n 38 (l 8 0xba86a3d82cc0efbe38aeb618) (l 9 0xaeaba86a08dd604d82cc0efbe38))) (n 42 (n 2 (n 28 (l 7 0xa1f8daefbe38b6d104000) (l 8 0xa1f81a8dd604efbe38b6d000)) (n 31 (l 8 0xe3275cecb604e79b6d69a000) (n 28 (l 8 0xe328daecbb6dd84e79a28000) (l 9 0xe32dad81a8dd118ecbe79a28000)))) (n 54 (n 26 (l 8 0xe3299d718ecbcc0e79aeba28) (l 9 0xe32ba88dd9a0718ecbcc0e79aeb)) (n 32 (l 9 0xecb0b9cb8d40cedba88dd604aeb) (n 46 (n 29 (l 8 0xecb0b9d75033604e38aeb7df) (l 9 0xecb0b9d750338df98461ce38aeb)) (n 2 (n 29 (l 8 0xd40ceda1f604efbe38aeb69a) (l 9 0xd40ceda1f98461c8daefbe38aeb)) (n 29 (l 9 0xe32d40ceda1fecb604e79aeb69a) (l 10 0xe32d40ceda1f98461c8daecbe79aeb)))))))))))) (n 36 (n 0 (n 4 (l 8 0xe71c8775cb9a2fbae77df492) (n 7 (n 38 (l 7 0xb9ac6bdb67c5efb61828a) (l 8 0xae7b9ac5d612db67c5efb28a)) (n 49 (l 8 0x9e799261cec8db67c52cabae) (n 5 (n 38 (l 7 0xcb2b9a718ec8db6aeb28a) (l 8 0xae775ccb2b9a612ec8db628a)) (n 38 (l 8 0xec87f6cb2b9a7182cae79aeb) (l 9 0xec87f6ae775ccb2b9a6122cae79)))))) (n 4 (n 49 (l 8 0x8a27072fbea7c1fb97cf3492) (n 7 (l 8 0xea7ae2c1f5ddb9aefbcf3492) (n 28 (l 8 0xcf2d67ad7b9aecbe797df492) (l 9 0xecbeb98ab9f5cf2c1f5ddb9a492)))) (n 7 (n 23 (l 8 0xcc57f0ea7da2c5a992efb28a) (n 38 (l 8 0xeb6cc57f0b9ac6befb61828a) (n 31 (l 8 0xea7ae2b9ac5d612efbcf328a) (n 43 (l 8 0xeb6b9a612cc5efbc3075d28a) (l 9 0xea7da2b9ac5d612cc5efbc3028a))))) (n 49 (l 9 0xeb69e689cc1f61217323b5ee2ca) (n 5 (n 28 (l 8 0x9e7ad7cb2b9a992ec8db628a) (n 23 (l 8 0xea7da2992ec8cb2c3069a28a) (n 38 (l 8 0xeb6cb2b9aec8c30aeb61828a) (n 34 (l 8 0xea7cb2b9a612ec8c3075d28a) (l 9 0xeb69ebcb2b9a612ec8c3075d28a))))) (n 28 (l 9 0xec87f6cf2d67ad7b9a9922cae79) (n 11 (n 23 (l 8 0xcb2cc8db67f0d67992e7969a) (l 9 0xdb5cb2cc87f09eb99db9a498e79)) (n 23 (l 9 0xeb99f5ec8cf27f0da299269a28a) (n 38 (l 9 0xeb9db5ec8cf27f0b9aaeb61828a) (n 54 (l 9 0xec8cf2ae7b9a612e79c3075d28a) (l 10 0xeb99f5ec8cf27f0ae2b9a61275d28a))))))))))) (n 28 (n 5 (n 39 (l 8 0xc5abaac8dec85c0db649228a) (n 46 (l 8 0xc6b992db6088ecd8e328a000) (n 49 (l 8 0xaaa992db6088ecd5c08e328a) (n 2 (l 8 0xaea8da992ecd5c0b6da2828a) (l 9 0xdadaea8da992c8dec85c0a2828a))))) (n 39 (n 8 (l 8 0xe79c5abaac8d2ca5c0db6492) (n 50 (l 8 0xecb284d9f5c0e79aaa69a492) (n 4 (l 8 0xcea017b9ac79ecbe387df492) (l 9 0xcea017b9ac79d9fecd2cae38492)))) (n 49 (n 8 (l 7 0xbaa9922ca5c0db68e334d) (n 4 (l 8 0xcf3aae5c08dfefb2c2e38492) (l 9 0xcf3aae5c08df992ecdd822cae38))) (n 8 (n 46 (l 8 0x9922cadb6d40e79aeb8e334d) (n 42 (l 8 0xdad8dac8d2ca5c0e79a28492) (l 9 0xdadd405eb8da992c8d2cae79a28))) (n 46 (n 4 (l 8 0xecb0b9d750338dfe38aeb492) (l 9 0xe42db50337e3992ecd2cae38aeb)) (n 54 (n 42 (l 8 0xecdcb88da2ca5c0e79a28492) (l 9 0xecdcb8cc05eb8da9922cae79a28)) (n 42 (n 2 (l 8 0xa1f8daecd10a5c0e38b6d492) (n 13 (l 8 0xa1f8da2ca5c0e79e38b6d492) (l 9 0xe32a1f8daecb2845c0e79b6d492))) (n 50 (l 9 0xd405eba1f8daecb284992e79b6d) (n 0 (n 4 (l 8 0xecb0b9a1f8dae38b6daeb492) (l 9 0xa1f8da992ecde422cae38b6daeb)) (n 4 (l 9 0xecb0b9ceda1f8daad7e38d75492) (l 10 0xceda1f8daad7992ecde422cae38d75))))))))))) (n 31 (n 49 (n 11 (l 7 0xcf3aae5c06129a710de38) (n 38 (l 8 0xeb8033bae5d8ecd28a1c7082) (l 9 0xeb8ab3b97022612ecd10a9c21c7))) (n 11 (n 23 (l 8 0xd75ab3b67cb8344992e7969a) (n 38 (l 8 0xd40cedb9ae38c8de79aeb618) (n 42 (l 8 0xe32b67344612e7975d69a000) (l 9 0xe32d40ced9ebb9a344612e7975d)))) (n 38 (n 50 (l 8 0xeb9035aeb5d8efbb6d69a28a) (n 0 (l 8 0xb9aecdb47e42e38aeb61828a) (l 9 0xeb8d47b73b9aaeb5d8ecde4228a))) (n 50 (n 0 (l 8 0xb67aea61210aefbe7975d69a) (l 9 0xeb9ab59edae25dd61210aefb69a)) (n 0 (n 4 (n 39 (l 7 0xaaab9ae47efbe3875d492) (l 8 0xaeab9ab47e42efbe3875d492)) (n 39 (l 8 0xaaab9a612ecde47e3875d28a) (l 9 0xaeab9a612ecdb47e42e3875d28a))) (n 39 (l 9 0xcea757b9a612ecd10ae47e388a2) (n 42 (l 9 0x757612ecd10ab47e42e388a269a) (l 10 0xeb8d47b73ae25ddb9a612ecd10ae42)))))))) (n 38 (n 49 (n 11 (l 8 0xe38233c00bae5d8db68e334d) (n 8 (l 8 0xeb6030bae5d88e334d28a145) (n 0 (l 8 0xecde05d82bae8e361828a1c7) (n 56 (l 8 0xbae5d8ecdd82cf38e328a1c7) (l 9 0xeb60b0bae5d8ecdcc58e328a1c7))))) (n 2 (n 0 (l 8 0xba86a3ecdb47e05aeb61828a) (n 46 (l 8 0xeb8173ecdd47aeb8e361828a) (n 5 (l 8 0x8daaeb5d8ecdb47ebaa2828a) (l 9 0xeb8d47b738daaeb5d8ecda2828a)))) (n 7 (n 0 (l 8 0xba86a3ecde05db6aeb61828a) (l 9 0xeb6cc5e30ba86a3aeb5d8ecd28a)) (n 0 (n 46 (l 8 0xe45e08ecd2cadb6aeb8e3618) (n 5 (l 8 0xdad8dac8dec8aeba2861828a) (n 59 (l 8 0xe32dad8dae79aeba2861828a) (l 9 0xdad8dac8d2cae08e79aeba28618)))) (n 5 (l 9 0xeb6b70ba86a3aeb5d8c8dec828a) (n 46 (l 9 0xeb9db5cc8e30ecd2caaeb8e3618) (n 56 (l 9 0xdb5b738daaeb5d8ecd2cae79a28) (n 11 (l 9 0xdb5b708daaeb5d8c8dcc8e79a28) (n 45 (l 9 0xeb98daaeb5d8c8dec8d75a2828a) (n 8 (l 9 0xeb9db58daaeb5d8c8dc30a2828a) (l 10 0xeb9db5ecdcb38daaeb5d8c30a2828a))))))))))) (n 49 (n 11 (l 9 0xceac00ba5e089e35e0612db610d) (n 0 (l 9 0xbaad829e3612ecde0510a207820) (n 4 (n 42 (l 8 0x8e28179c2efbe389654921c7) (n 39 (l 8 0xe30ba55e0efbcf38a24921c7) (l 9 0xeb8ba58e25e0c02efbcf34921c7))) (n 8 (n 23 (n 58 (l 7 0x8e2c3096549234d28a145) (l 8 0xc2ada28e796549234d28a145)) (n 42 (l 8 0xda28e761296582034d28a145) (n 34 (l 8 0xea7ba5612c3082034d28a145) (l 9 0xeb6ba59e3612c3082034d28a145)))) (n 42 (n 2 (l 8 0x8e2817612ecde0596528a1c7) (l 9 0xda28e7817612ecde0596528a1c7)) (n 2 (l 9 0xeb8173ba58e25e0612ecd28a1c7) (n 23 (n 56 (l 8 0xda28e7ecdcf396549228a1c7) (n 34 (l 8 0xea7ecdcc5c3096549228a1c7) (l 9 0xeb69e3ecdcc5c3096549228a1c7))) (n 56 (l 9 0xda28e7ba5612ecdcf382028a1c7) (n 34 (l 9 0xea7ba5612ecdcc5c3082028a1c7) (l 10 0xeb6ba59e3612ecdcc5c3082028a1c7)))))))))) (n 0 (n 2 (l 9 0xaeaba86a08dd612ecde0510ab47) (n 4 (l 9 0xbadaab9e8ecb1f9cb86a08dd492) (n 7 (n 26 (l 8 0xaea9e8612ecde05db675d28a) (n 39 (l 8 0xbaa612ecde05db682075d28a) (l 9 0xaeaba88dd612ecde05db682028a))) (n 46 (l 9 0xae78dd612e45e08ecd2cadb6820) (n 39 (n 5 (l 8 0x81a612c8dec8db6aaa75d28a) (n 59 (l 8 0xe3281a612e79db6aaa75d28a) (l 9 0x81a612c8d2cae08e79db6aaa75d))) (n 5 (l 9 0xdadaea81a8dd612c8dec8a2828a) (n 59 (l 9 0xe32dadaea81a8dd612e79a2828a) (l 10 0xdadaea81a8dd612c8d2cae08e79a28)))))))) (n 2 (n 46 (l 9 0xeb8173ae28dd612ecd10ad47820) (n 4 (n 42 (n 35 (l 7 0x817b47efbe38a28965492) (l 8 0xa2275781ab47efbe38965492)) (n 23 (l 8 0xeb8d47b73a228daefb965492) (l 9 0xeb8d47b73a22ae581a8ddefb492))) (n 23 (n 5 (l 8 0xeaaa228daecdb4796549228a) (n 42 (l 8 0xa228daecdb47e3896549228a) (l 9 0xeb8d47b73a228daecd96549228a))) (n 42 (l 9 0xa2281a8dd612ecdb47e0596528a) (n 5 (l 9 0xa22ae581a8dd612ecdb47eba28a) (l 10 0xeb8d47b73a22ae581a8dd612ecd28a)))))) (n 46 (n 4 (n 11 (l 8 0xe30d759eb8dde79cf3820492) (n 39 (l 8 0xe30e47efbcf38a282075d492) (l 9 0xeb91f5e30ae28ddefbcf3820492))) (n 11 (l 9 0xdb5cc8e309eb8dd612e7982034d) (n 5 (n 34 (l 8 0xea7612ecd207c3082075d28a) (l 9 0xeb69eb8dd612ecd207c3082028a)) (n 8 (n 39 (l 8 0xda2612e79c3082075d34d28a) (l 9 0xeb9db58ab8dd612c3082034d28a)) (n 39 (l 9 0xe30da2612ecde47cf382075d28a) (n 34 (l 9 0xeb91f5e30612ecdcf382075d28a) (n 58 (l 9 0x8dd612ecdd47cf3c30aeb82028a) (l 10 0xe47d76e308dd612ecdcf3aeb82028a)))))))) (n 4 (n 39 (n 7 (l 8 0xe30ab375781aefb9658a2492) (n 11 (l 8 0xe38cb3c2a75781ae79965492) (n 23 (n 42 (l 7 0xe32efbe799658a269a492) (l 8 0xcf2e30efbe799658a269a492)) (n 42 (l 8 0xe3281aefbe799658a275d492) (l 9 0xcf2e3081aefbe799658a275d492))))) (n 7 (n 42 (l 8 0x8e36a07578a8efbe38965492) (n 23 (l 8 0xebae30a228daefbcf3965492) (l 9 0xebae30a22ae581a8ddefbcf3492))) (n 42 (n 34 (l 8 0xe3275781aefbe79b6d965492) (n 23 (l 8 0xe328daecbe79b6da28965492) (l 9 0xe3281a8ddecbe79b6da28965492))) (n 34 (n 56 (l 8 0xced75781aefbe79d75965492) (l 9 0xeb9cf2b7075781aefbd75965492)) (n 23 (n 56 (l 8 0xced8daecbe79d75a28965492) (l 9 0xecbeb9cf2b708dad75a28965492)) (n 56 (l 9 0xcedae581a8ddecbe79d75a28492) (l 10 0xecbeb9cf2b70ae581a8ddd75a28492))))))) (n 7 (n 43 (l 9 0xeb6cc5e3081a8dd612ecda2828a) (n 35 (n 42 (l 8 0x817612ecde05db6a2896528a) (l 9 0xeb6cc5e30817612ecda2896528a)) (n 58 (l 9 0xa2275781a612ecdcc5c3096528a) (n 23 (n 5 (l 8 0xc2ada2a27ecd96569a49228a) (l 9 0xe30ab3da2a27ecd96569a49228a)) (n 5 (l 9 0xc2ada2a2781a612ecd96575d28a) (l 10 0xe30ab3da2a2781a612ecd96575d28a)))))) (n 39 (n 5 (l 9 0xc2ada275781a612c8dec896528a) (n 8 (l 9 0xc2ada275781a612c8d2cae79965) (n 11 (l 9 0xe30ab375781a612c8de79db6965) (n 23 (n 50 (l 8 0xc2ada2efbe7996569a49228a) (l 9 0xe30ab3da2ecde7996569a49228a)) (n 50 (l 9 0xc2ada281a612efbe7996575d28a) (l 10 0xe30ab3da281a612ecde7996575d28a)))))) (n 5 (n 23 (n 34 (l 8 0xeaac2dc8dec896569a49228a) (n 13 (n 42 (l 7 0xdad8daa2896549228a208) (l 8 0xeb6b708daa2896549228a208)) (n 42 (l 8 0xdad8daec8cb2a2896549228a) (l 9 0xeb6b708daec8cb2a2896549228a)))) (n 34 (l 9 0xeaac2d81a612c8dec896575d28a) (n 42 (l 9 0xdad81a8dd612c8dec8a2896528a) (l 10 0xeb6b70ae581a8dd612c8dec8a2828a)))) (n 34 (n 42 (n 23 (n 8 (l 7 0xc8de79b6d96569a49228a) (l 8 0xecdcb8e79b6d96569a49228a)) (n 8 (l 8 0x81a612c8de79b6d96575d28a) (l 9 0xecdcb881a612e79b6d96575d28a))) (n 56 (l 9 0xced75781a612ecde79d7596528a) (n 23 (n 51 (l 8 0xeb9ecdd75c3096569a49228a) (l 9 0xeb9c2dc8dec8d7596569a49228a)) (n 51 (l 9 0xeb981a612ecdd75c3096575d28a) (l 10 0xeb9c2d81a612c8dec8d7596575d28a))))) (n 42 (n 23 (n 59 (l 8 0xe32dad8dae79a2896549228a) (l 9 0xdad8dac8d2cae08e79a28965492)) (n 59 (l 9 0xe32dad81a8dd612e79a2896528a) (l 10 0xdad81a8dd612c8d2cae08e79a28965))) (n 23 (n 56 (l 9 0xdb5b738daecd2cae79a28965492) (n 11 (l 9 0xdb5b708dac8dcc8e79a28965492) (n 45 (l 9 0xeb98dac8dec8d75a2896549228a) (n 8 (l 9 0xeb9db58dac8dc30a2896549228a) (l 10 0xeb9db5ecdcb38dac30a2896549228a))))) (n 56 (l 10 0xdb5b73ae581a8dd612ecd2cae79a28) (n 11 (l 10 0xdb5b70ae581a8dd612c8dcc8e79a28) (n 45 (l 10 0xeb9ae581a8dd612c8dec8d75a2828a) (n 8 (l 10 0xeb9db5ae581a8dd612c8dc30a2828a) (l 11 0xeb9db5ecdcb3ae581a8dd612c30a2828a)))))))))))))))))))))

private theorem c68 : P 1112228569423310269 12 := chk_P d68 1112228569423310269 12 (by decide +kernel)

private theorem c66 : P 1116732169050680765 12 :=
  P_step 1116732169050680765 52 11 884717618571799981 1112228569423310269 (by decide +kernel) (by decide +kernel) c67 c68

private theorem c64 : P 1116872906539036093 12 :=
  P_step 1116872906539036093 47 11 889220948136577469 1116732169050680765 (by decide +kernel) (by decide +kernel) c65 c66

private theorem c62 : P 1116872915128970685 12 :=
  P_step 1116872915128970685 33 11 900695017155479997 1116872906539036093 (by decide +kernel) (by decide +kernel) c63 c64

private def d71 : Cert :=
  n 49 (n 11 (l 7 0xd2ee24aa99a734e0c3cc0) (n 42 (l 7 0xe34efb35138a0c79c2880) (n 13 (l 8 0xeb8033d2e8a60c79c2a6928a) (n 58 (l 8 0xcf3d2eee99a20c790245128a) (l 9 0xe240a79a2033d2eee938a0c7451))))) (n 11 (n 42 (l 8 0xe32b67e79d1d34e683df7000) (n 52 (l 7 0xca99e6b6434e683df7000) (n 45 (l 8 0xe3299d34e683d40e79df7aeb) (n 50 (l 8 0xae799d683d40e79df792438e) (n 39 (l 8 0xdeee2434e683cc0e79a6975d) (n 51 (l 8 0xe2499db9a34ee79d75aeba69) (l 9 0xdeee2499d34e683d40e79aeba69))))))) (n 42 (n 7 (l 8 0xe38d1d691efb34c38a9c2880) (n 13 (l 8 0xe429ede38d1d683880df728a) (l 9 0xe42cb8ef79edd1d6910cc38a880))) (n 50 (n 39 (l 8 0xef7e79d1d6910cc38a880924) (n 52 (l 7 0xef7e808a6b646910cc38a) (l 9 0xef7eb90358abb6499d6910cc38a))) (n 52 (n 13 (l 7 0xdc7b69e808a60da9c228a) (l 9 0xee9b47dfa9029e68806910cc38a)) (n 39 (n 3 (l 8 0xdeee2435138a880e79a6975d) (n 13 (l 8 0xe47df3022b9ae38a6975d28a) (l 9 0xe47df3ee9e24022691b8c38a75d))) (n 3 (n 58 (l 8 0xbaeb69ae299d44d902d7528a) (l 9 0xe42938deed408abb6999d35138a)) (n 13 (n 0 (l 8 0xdc7b6999db9ae42e38aeb28a) (l 9 0xeb8d47df3b69ae299db9ae4228a)) (n 45 (l 9 0xef7eb80358ab99d69138ae4230c) (n 55 (l 9 0xe42938d408ab99d69138aa6930c) (n 0 (l 9 0xee999d691b8c38ae38902e47aeb) (n 57 (l 9 0xee9e24ae299d691b8c38ad75cf3) (l 10 0xeb8ee9ae299d691b8c38ad47902cf3))))))))))))

private theorem c71 : P 1134466013560208525 11 := chk_P d71 1134466013560208525 11 (by decide +kernel)

private def d73 : Cert :=
  n 11 (n 49 (l 8 0xcf320ec000f6d2e9e6a69596) (n 51 (l 8 0xdb59eb99dbae696c0ee79a69) (n 52 (l 7 0xca99e6d83696388c00df7) (n 3 (l 8 0xdeeca9ae799d388d40e79596) (l 9 0xdb5030dee9ebca999d696388e79))))) (n 49 (n 3 (n 14 (l 6 0xd2e9e6880a69596451) (n 0 (l 7 0xd2e9e6448a6959628a145) (l 8 0xd2eea79a2448a6959628a145))) (n 8 (n 0 (l 7 0xd2e9e6db6a6959628a145) (n 34 (l 7 0xd2eea7c30a6959628a145) (l 8 0xeb6d2e9e6c30a6959628a145))) (n 0 (l 8 0xd2eee99e6d9128a3855961c7) (n 14 (l 8 0xcf3d2eee99e79a2d915961c7) (n 54 (l 8 0xd2eee99e6cc5c3059628a1c7) (l 9 0xd2eee9ea79a2c11cc559628a1c7)))))) (n 3 (n 52 (l 8 0x9e6880eb7ca944828a385596) (n 58 (l 8 0xbaeca9ae299d448d4559628a) (n 5 (l 8 0xdeeca9ae799d44888059628a) (n 34 (l 8 0xdeeca9d6744838ae7975d596) (l 9 0xdeeca9ae799d44838ad40e79596))))) (n 8 (n 52 (l 8 0xda29a7eb7030ca969628a145) (n 58 (l 8 0xbaeca9ae299d696d45c3028a) (n 34 (l 8 0xdeeca9e45d67696c3075d28a) (l 9 0xe45d76030dee9ebca999d69628a)))) (n 52 (n 58 (l 8 0xee99a2c11696c8730c28a145) (n 14 (l 8 0xdf7ee9c879e6d9169688030c) (n 17 (n 7 (l 7 0xee99e688059630c28a145) (l 8 0xef7a729e688059630c28a145)) (n 34 (n 7 (l 7 0xee9696c309e730c28a145) (l 8 0xef7a72696c309e730c28a145)) (n 7 (l 8 0xee99e6696c00db630c28a145) (l 9 0xef7a729e6696c00db630c28a145)))))) (n 58 (n 50 (l 8 0xae299dc11696d45efb30c28a) (l 9 0xee9ae299dc11696b8ccc5d4728a)) (n 53 (n 46 (l 8 0xee9ae299dc1138ae79cf3596) (n 14 (n 26 (l 7 0xefbdf3ca9ae299de7930c) (n 34 (n 41 (l 6 0xdf3e7975d59645130c) (l 7 0xef7cf2e7975d59645130c)) (n 41 (l 7 0xdf399de79aeb59645130c) (l 8 0xef7cf299de79aeb59645130c)))) (n 17 (n 34 (n 41 (l 6 0xdf3e7975d59630c28a) (l 7 0xef7cf2e7975d59630c28a)) (n 41 (l 7 0xdf399de79aeb59630c28a) (l 8 0xef7cf299de79aeb59630c28a))) (n 34 (n 41 (l 7 0xdf3696e79c3075d30c28a) (l 8 0xef7cf2696e79c3075d30c28a)) (n 41 (l 8 0xdf399d696e79c30aeb30c28a) (l 9 0xef7cf299d696e79c30aeb30c28a)))))) (n 34 (n 46 (l 8 0xee9c11cc538ae479e775d596) (n 5 (n 7 (l 7 0xee9c116969e775d30c28a) (l 8 0xef7a72c116969e775d30c28a)) (n 7 (l 8 0xee9c1169638acf39e775d30c) (n 14 (n 26 (l 7 0xefbdf3ca9e799e775d30c) (n 41 (l 7 0xdf3e799e775d59645130c) (l 8 0xef7cf2e799e775d59645130c))) (n 17 (n 41 (l 7 0xdf3e799e775d59630c28a) (l 8 0xef7cf2e799e775d59630c28a)) (n 41 (l 8 0xdf3696e79c309e775d30c28a) (l 9 0xef7cf2696e79c309e775d30c28a))))))) (n 46 (l 9 0xee9ae799dd91c00cc538ae47596) (n 51 (l 9 0xdb6470ee9ae799d69638ae4730c) (n 7 (l 9 0xee9ae799dd9169628a385c0030c) (l 10 0xef7a72ae799dd91696e4538ac0030c)))))))))))

private theorem c73 : P 1080664641874582953 11 := chk_P d73 1080664641874582953 11 (by decide +kernel)

private def d75 : Cert :=
  n 11 (n 37 (l 8 0xe38c2acc89e3d2058ddb66db) (n 42 (l 7 0x9e3d20e0838dd836db000) (n 48 (l 8 0xa698e79a0d2e58dcc8db66db) (n 51 (l 8 0xa698e79a0e1634edb6bae6db) (n 32 (l 8 0xe3858d3889e3d83bae6db000) (l 9 0xe3858d388d2ea639e6d836db000)))))) (n 8 (n 42 (n 34 (l 7 0xd209439e76db34d28a145) (l 8 0x9e3d20d839406db34d28a145)) (n 37 (n 34 (l 7 0xea7d2058dc306db28a145) (l 8 0xeb69e3d2058dc306db28a145)) (n 34 (l 8 0xd2e829ea758dc036db28a145) (n 32 (n 58 (l 7 0x58dc03bae8e36db28a145) (l 8 0x9e358dd83c00bae6db28a145)) (n 39 (l 8 0xd2e58dd83c00a696db28a145) (n 0 (l 8 0xd2ea6358dd839a66db28a145) (l 9 0xeb60f0d2ea6358d9a66db28a145))))))) (n 37 (n 56 (n 2 (l 7 0xcea8e26dbecd82028a1c7) (l 8 0xceada28e76dbecd82028a1c7)) (n 2 (l 8 0xeaa8e2d206dbecdcc528a1c7) (n 42 (l 8 0xda28e7d206dbecd28a1c7145) (n 13 (n 34 (l 7 0xea7d20cc5c306db28a1c7) (l 8 0xeb69e3d20cc5c306db28a1c7)) (n 34 (l 8 0xea7d20edbcc5c3059628a1c7) (l 9 0xeb69e3d20edbcc5c3059628a1c7)))))) (n 42 (l 9 0xd829e3d2044dedbe0538a0c7880) (n 48 (n 32 (n 13 (n 34 (l 6 0xea7cc5bae6db28a1c7) (l 7 0xeb69e3cc5bae6db28a1c7)) (n 34 (l 7 0xea7edbcc5bae59628a1c7) (l 8 0xeb69e3edbcc5bae59628a1c7))) (n 34 (l 8 0xd2eea7a69edb356cc528a1c7) (l 9 0xeb6d2ea639e6edb356cc528a1c7))) (n 54 (n 52 (l 8 0xa639e6edb35628a3851c7000) (n 5 (n 41 (l 7 0x9e658dbae6db28a1c7000) (l 8 0x9e39a0edb356bae28a1c7000)) (n 13 (n 32 (l 7 0x9e3cc0e38bae6db28a1c7) (l 8 0xa639e6cc0e38bae6db28a1c7)) (l 9 0xa698e79a0edbe1638acc0bae1c7)))) (n 13 (n 39 (l 8 0xe38173d2e8290220c76db28a) (n 51 (n 32 (l 7 0xeb88e2bae6db28a1c7082) (l 8 0xeb8a638a6bae6db28a1c7082)) (n 32 (l 8 0xe808a3e051c3bae6db28a082) (l 9 0xd2ea63e808a6e051c36db28a082)))) (n 39 (l 9 0xd2e829edb880cc5e1638a0c7451) (n 51 (n 41 (l 8 0xeb89a238a582bae6db4511c7) (l 9 0xeb88e29a0edb38a582bae4511c7)) (n 56 (l 9 0x9a0a63edb38a0c7880bae451082) (n 14 (l 8 0xd2e826a63edb0c7582880451) (n 32 (l 9 0xe808a3edb0c7582bae45128a145) (l 10 0xd2ea63e808a6edb0c758245128a145))))))))))))

private theorem c75 : P 961877979280076205 11 := chk_P d75 961877979280076205 11 (by decide +kernel)

private def d77 : Cert :=
  n 58 (n 50 (l 8 0xd34ae28dd9a0b56448d4528a) (n 52 (l 8 0x44d2025ada638a66db28a145) (n 22 (n 34 (l 7 0xa60448d45bae75d6db28a) (n 29 (l 7 0xa60448d45baeaeb6db28a) (l 8 0x9a0a63448d45baeaeb6db28a))) (n 34 (l 8 0xbada6044dd4520275d6db28a) (n 41 (l 8 0x99d44dd45202baeaeb6db28a) (l 9 0xbad8dd9a044dd45202aeb6db28a)))))) (n 52 (n 2 (l 8 0xde3a6daa644d28a3858806db) (n 11 (l 8 0xb6da6a9e68f758dc9b388000) (n 13 (n 35 (l 7 0xaa6b6d6db28a208145000) (n 38 (l 7 0xb69df76db28a208145000) (l 8 0xaa9b67880df76db28a208145))) (l 9 0xb699e6a968f7c9b44828a385880)))) (n 2 (n 42 (l 8 0xde08dd44de0538a880b6d6db) (n 34 (n 5 (l 7 0xdf7bada6044d75d6db28a) (n 13 (n 32 (l 6 0xbade38d7575d6db28a) (l 7 0xdeeb69e38d7575d6db28a)) (n 32 (l 7 0xbad38ae38d7575d6db451) (l 8 0xdeeb6938ae38d7575d6db451)))) (n 5 (n 32 (l 7 0xbad8dd44daeb6db28a000) (n 35 (l 7 0xbad44daeb9a66db28a000) (l 8 0xdeeb6999d44daeb6db28a000))) (n 32 (l 8 0xbad8dd44d38ad40e38aeb6db) (n 35 (l 8 0xbad44d38ad40e38aeb9a66db) (l 9 0xdeeb6999d44d38ad40e38aeb6db)))))) (n 42 (n 5 (l 8 0xb67de08dd6dbc8d44888028a) (n 35 (n 8 (l 7 0x6dbc8d2cae79b6d820000) (n 13 (l 7 0x2cae79e38b6d8206db000) (l 8 0xe38c9b44b28ee79b6d820000))) (n 8 (l 8 0xb67de06dbc8d2ca880e7975d) (n 11 (l 8 0xb67de0e38c9b34ee7975d000) (l 9 0xb67de0e38c9b35138a880e7975d))))) (n 5 (n 35 (l 8 0xbad9a058dc9b448aeb28a000) (n 38 (l 8 0xdeeb6958dc9b448aeb28a000) (n 45 (l 8 0xde06dbc8d448aeb88075d28a) (l 9 0xdee829ae7c9b35644888075d28a)))) (n 34 (n 50 (l 7 0xd67de0b5644838ae7975d) (n 45 (l 8 0xde0e0844d38ae79d7575d6db) (n 8 (l 8 0xdee829d6758de7975d6db28a) (l 9 0xdee829d67e1635138ae7975d6db)))) (n 39 (n 50 (l 8 0x4512ca388de0e7975d596000) (n 8 (l 8 0xdee82958d2cae7975d6db000) (n 13 (l 8 0xdee8292cae79e3875d6db000) (l 9 0xdee829e1644b28ee7975d6db000)))) (n 50 (n 8 (l 8 0xdf78268ddb562cad40e79aeb) (l 9 0xdf78268ddb5644b28ed40e79aeb)) (n 8 (n 32 (l 8 0xbad8dd58d2cad40e79aeb6db) (n 35 (l 8 0xbad58d2cad40e79aeb9a66db) (l 9 0xdeeb6999d58d2cad40e79aeb6db))) (n 13 (n 32 (l 8 0xbad8dd2cad40e79e38aeb6db) (n 35 (l 8 0xbad2cad40e79e38aeb9a66db) (l 9 0xdeeb6999d2cad40e79e38aeb6db))) (n 32 (l 9 0xe16b6e8dd44b28ed40e79aeb6db) (n 35 (l 9 0xe16b6e44b28ed40e79aeb9a66db) (l 10 0xdeee16b6999d44b28ed40e79aeb6db))))))))))))

private theorem c77 : P 555190481496206629 11 := chk_P d77 555190481496206629 11 (by decide +kernel)

private def d78 : Cert :=
  n 11 (n 42 (n 35 (l 8 0xdade79d20e0838dc9b940a28) (n 52 (l 7 0xdad9e86dac8d388940df7) (n 14 (l 8 0xe326da837dad9e8e7975d000) (l 9 0xdad9e8de069bc8de08940e7975d)))) (n 52 (l 9 0xa279a5a726da58d8f7030b76388) (n 45 (n 37 (l 8 0xde08dd69bc8de08e79d75a28) (n 26 (n 8 (l 7 0x99dc8dd40e79df7aeba28) (l 8 0xe3299d34ed40e79df7aeba28)) (n 50 (l 8 0xdf78268dd388d40e79aeba28) (n 8 (n 29 (l 7 0xde0d40e79aeba286db34d) (l 8 0x9a0de3d40e79aeba286db34d)) (n 29 (l 8 0xde038dd40e79e38aeba286db) (l 9 0x9a0de338dd40e79e38aeba286db)))))) (n 37 (n 26 (l 8 0xdb5df7cc8e309e8c8de7975d) (l 9 0xdb5cc8e309e8de08dd58dc9be79)) (n 50 (n 39 (l 7 0xde0696388c00e79db675d) (n 26 (l 8 0xdb503099d388e79df7aeba28) (n 0 (n 29 (l 7 0xde0388e79db6aeba28596) (l 8 0x9a0de3388e79db6aeba28596)) (n 14 (l 8 0xdf78268dddb5e79aeba28596) (n 29 (l 8 0xdb5de0e79c30aeba28596208) (l 9 0xdb59a0de3e79c30aeba28596208)))))) (n 26 (l 9 0xe08c00cf7d769eba2999d38de79) (n 39 (n 8 (l 8 0xdee82958dc00e79db675d6db) (n 48 (l 8 0xcf3dee82958de79db675d6db) (l 9 0xdee829e1634ecc0e79db675d6db))) (n 55 (n 14 (l 8 0xa6899de16db6d40e79aeb6db) (l 9 0xdb5030a6899d58de08e79aeb6db)) (n 0 (n 41 (n 8 (l 7 0x99d58de79db6baeaeb6db) (l 8 0x99de1634ee79db6baeaeb6db)) (n 8 (l 8 0xba88dd9a058de79db6aeb6db) (l 9 0xba88dd9a0e1634ee79db6aeb6db))) (n 8 (n 41 (l 8 0xdb599d58de79c30baeaeb6db) (l 9 0xdb5ba88dd9a058de79c30aeb6db)) (n 41 (n 13 (l 8 0xdb5e3099de79cf3baeaeb6db) (l 9 0xdb599de16c0ee79cf3baeaeb6db)) (n 13 (l 9 0xdb5e30ba88dd9a0e79cf3aeb6db) (l 10 0xdb5ba88dd9a0e16c0ee79cf3aeb6db))))))))))))) (n 42 (n 8 (n 35 (l 8 0xdadd206dbc8de45940a2828a) (n 32 (n 34 (l 7 0xb676dbc8de4596575d28a) (l 8 0xdad9e86dbc8de4594075d28a)) (n 34 (l 8 0xb67d1d6dac8de45df796528a) (l 9 0xdad9e8d1d6dac8de45940df728a)))) (n 35 (n 50 (l 7 0xdad468d20e4538a940efb) (n 14 (l 8 0xe791edd82468e38d20edb000) (n 17 (l 7 0xd20edbb47e05e4228a000) (n 57 (l 8 0xdad6dbecd940e38a2882028a) (l 9 0xd206dbecdb47e05d82940a2828a))))) (n 13 (n 52 (l 8 0xdad8a89c21f70256da28a145) (n 2 (l 8 0xa22025b47de069be0575d28a) (n 7 (l 8 0xda2a2702582069be0575d28a) (n 34 (l 8 0xe79178b67de069b96575d28a) (l 9 0xe79178dad9e8de069b94075d28a))))) (n 2 (n 32 (l 8 0xa28465880edbe0538ab4775d) (n 14 (l 8 0xef71ed6da468e38d1d88030c) (n 17 (l 8 0xdf71edd1dedbe0588030c28a) (l 9 0xef71eda22025d1d6dae0530c28a)))) (n 7 (l 9 0xda202545a6fba27d1d80ce0538a) (n 17 (l 9 0xe79178c9bef7b67d1d80c38a880) (n 32 (l 9 0xdb6b67a22edbcb817902538a75d) (n 5 (n 27 (l 8 0xdb6b67a22025d1ddf730c28a) (n 34 (l 8 0xef7b67d1dcb296569a30c28a) (l 9 0xef7dad9e8d1d940cb269a30c28a))) (n 27 (n 34 (l 8 0xb67e79e38d1d96538adf730c) (l 9 0xdad9e8e79e38d1d38a940df730c)) (n 34 (l 9 0xef7e32b67e79d1d96538a69a30c) (l 10 0xef7e32dad9e8e79d1d38a94069a30c))))))))))) (n 8 (n 39 (n 46 (l 8 0xda2030a6058de4575d6db28a) (n 32 (l 8 0xda2c30025c9b356e4575d28a) (n 0 (l 8 0x6da58dca9d1de45df7db628a) (n 50 (l 8 0xda2d1d696e45df7c3096528a) (l 9 0xa65da2d1d6da58de45df7c3028a))))) (n 46 (n 34 (l 8 0xeb9175a6058dc3075d6db28a) (n 0 (n 29 (l 7 0xa6058de45db6aeb6db28a) (l 8 0x9a0a6358de45db6aeb6db28a)) (n 5 (n 29 (l 7 0xeb6a6058dc30aeb6db28a) (l 8 0xeb69a0a6358dc30aeb6db28a)) (n 29 (l 8 0xeb9db5a6058dc30aeb6db28a) (l 9 0xeb9db59a0a6358dc30aeb6db28a))))) (n 34 (n 32 (l 8 0xeb9175c2d58dc9b96575d28a) (n 22 (l 8 0xe79eb7175a65d1dc9bc3028a) (l 9 0xe79eb7175c2da65d1d6dac8d28a))) (n 41 (l 9 0xe45d76eb7030d2b7666da58d28a) (n 52 (n 0 (n 22 (l 7 0xde3c9bdb6a289a628a145) (l 8 0xdadde369bc8da289a628a145)) (n 22 (l 8 0xeb69a5de3c9bc30a2828a145) (l 9 0xeb6b709a5de369bc8da2828a145))) (n 0 (n 26 (l 8 0xdad99dc8de45df7aeba2828a) (n 13 (n 29 (l 7 0xdadde0e45aeba286db28a) (l 8 0xdad9a0de3e45aeba286db28a)) (n 29 (l 8 0xde0c9bdb6b56e45aeba2828a) (l 9 0x9a0de3c9bdb6b56e45aeba2828a)))) (n 26 (l 9 0xe45d76eb7b70ae599dc8da2828a) (n 38 (n 45 (l 8 0xeb9175de36dbc8daeba2828a) (n 58 (l 8 0xc9b356d45c30aeba288e328a) (l 9 0xe45d76de3c9b356c30aeba2828a))) (n 45 (l 9 0xeb9175ae5de08dd6dbc8da2828a) (n 55 (l 9 0xe45d76ae5c9b356c30a2875d28a) (n 5 (l 9 0xeb6ae58ddc9b356c30a2882028a) (l 10 0xeb9db5ae58ddc9b356c30a2882028a)))))))))))) (n 39 (n 50 (l 9 0xc11940da2ef7d1d69680ce4538a) (n 52 (n 13 (l 7 0xda20309696dadc728a145) (n 14 (l 7 0xa69edbd91696dc788030c) (n 17 (l 8 0xa69edbdc788059630c28a145) (l 9 0xda2030969edb696dc730c28a145)))) (n 13 (n 0 (l 8 0xe05e47dee82969bdb675d28a) (n 55 (l 7 0xe45e30a65da26da75d28a) (l 9 0xcc5e30ba5da2a6069be4775d28a))) (n 26 (n 0 (l 8 0xe791781f7ee938adb675d30c) (l 9 0xcc5e47dfbe30a65da238a75d30c)) (n 37 (n 55 (l 8 0xda2e45c30e1675d6db30c28a) (l 9 0xda2edbcc5c30e1680ce4775d28a)) (n 55 (n 48 (l 8 0xda2e45a6975d6db59630c28a) (l 9 0xe45e16d9138a880a6975d6db30c)) (n 5 (n 0 (l 8 0xb8c829edbd9175d59628a1c7) (l 9 0xb8c829c11da2edb75d59628a1c7)) (l 10 0xc11da2033b8c829edbe1638ae4775d)))))))) (n 46 (n 0 (n 13 (n 57 (n 29 (l 6 0xa60e38db6aeb6db28a) (l 7 0x9a0a63e38db6aeb6db28a)) (n 29 (l 7 0xa60e05d82aeb6db28a1c7) (l 8 0x9a0a63e05d82aeb6db28a1c7))) (n 2 (n 41 (l 7 0x99de0538aaeb6db4511c7) (l 8 0x8dd9a0edbe0538aaeb4511c7)) (n 5 (n 41 (l 7 0x99dd91aeb6db59628a1c7) (l 8 0x8dd9a0edbd91aeb59628a1c7)) (l 9 0xa698268ddedbe16d9138ae47aeb)))) (n 5 (n 34 (n 13 (l 7 0xa60c02eba75d6db28a1c7) (l 8 0xa60edb582c11eba75d28a1c7)) (n 2 (n 41 (l 7 0x99d44debaaeb6db28a1c7) (l 8 0x8dd9a0edb351ebaaeb28a1c7)) (n 13 (n 29 (l 7 0xeb6a60c30aeb6db28a1c7) (l 8 0xeb69a0a63c30aeb6db28a1c7)) (n 41 (l 8 0xeb647099daeb6db59628a1c7) (l 9 0xeb64708dd9a0edbaeb59628a1c7))))) (n 54 (n 13 (n 29 (l 7 0xe30a60e47cf3aeb6db28a) (l 8 0xe309a0a63e47cf3aeb6db28a)) (n 41 (l 8 0x99dc30e1638ae47cf3aeb6db) (l 9 0x8dd9a0edbc30e1638ae47cf3aeb))) (n 13 (n 34 (n 57 (l 7 0xe30a60d75cf375d6db28a) (l 8 0xeb8a60d47c02cf375d6db28a)) (n 57 (n 29 (l 7 0xe30a60d75cf3aeb6db28a) (l 8 0xe309a0a63d75cf3aeb6db28a)) (n 29 (l 8 0xeb8a60d47c02cf3aeb6db28a) (l 9 0xeb89a0a63d47c02cf3aeb6db28a)))) (n 48 (n 34 (l 8 0xeb91f5a60edbcf375d59628a) (n 41 (l 8 0xeb91f599dcf3aeb6db59628a) (l 9 0xeb91f58dd9a0edbcf3aeb59628a))) (n 34 (n 57 (l 8 0xa60edbe1638ad75cf375d451) (l 9 0xeb8a60edb38ad47582cf375d451)) (n 41 (n 57 (l 8 0x99de1638ad75cf3aeb6db451) (l 9 0xeb899d38ad47582cf3aeb6db451)) (n 57 (l 9 0x8dd9a0edbe1638ad75cf3aeb451) (l 10 0xeb88dd9a0edb38ad47582cf3aeb451))))))))) (n 41 (n 52 (n 14 (l 7 0x582d9169bdc79a688030c) (n 17 (l 8 0xe808a6dc75826db30c28a145) (l 9 0xeb60308a609669b34cdc728a145))) (n 58 (l 9 0xae299d582c1169b34ccc5d4728a) (n 5 (l 9 0xd91c008ab99d09669b34cdc728a) (n 48 (l 9 0xe47d76df38ab99d6db69634c28a) (n 13 (l 9 0xe42db51f7cc08ab99d6dae3828a) (n 34 (l 9 0xe425b81f5df36db69138a75d30c) (n 2 (n 0 (l 8 0x99d6db69138adc7e38aeb30c) (l 9 0xd47df399d6db69138ae38aeb30c)) (l 10 0xdf30351f999de16d9169b38aaeb30c)))))))) (n 52 (n 13 (n 34 (l 7 0xeb71ed6dac0296528a145) (n 0 (l 8 0xb47de369bd82a289a628a145) (l 9 0xeb60b09a5b47de369ba2828a145))) (n 14 (l 9 0xef76f21edd8259a4688cc9a6880) (n 17 (l 9 0xef76f21ed582e808a68cc28a145) (n 34 (n 2 (l 8 0xefbdfa1ed6da96530c28a145) (l 9 0xedbc87dfa696b7096530c28a145)) (n 2 (l 9 0xef71ede809666da8cca2828a145) (n 45 (l 9 0xef7e80966cb26da8cca2828a145) (n 55 (l 9 0xc00966c9b696db6a2830c28a145) (l 10 0xeb6030966edb6968ccc87a2828a145)))))))) (n 0 (n 13 (n 7 (l 8 0x8dd9a069be05d82aeba2828a) (n 26 (l 8 0xe05e42dad99ddf7aeba2828a) (n 2 (n 29 (l 7 0xde0e05b6daeba286db28a) (l 8 0x9a0de3e05b6daeba286db28a)) (n 5 (l 8 0xdf78268dddadaeba286db28a) (n 29 (l 8 0xdadde0e79e38aeba286db28a) (l 9 0xdad9a0de3e79e38aeba286db28a)))))) (n 26 (n 7 (l 8 0x99de0538ad82efbaeba2830c) (n 2 (l 8 0xef799de0538ab6daeba2830c) (l 9 0xef7e45e32dad99d38aaeba2830c))) (n 2 (l 9 0xde376680c1ededba11e0538aaeb) (n 7 (n 5 (n 12 (l 7 0xdb646899dedbaeb59628a) (l 8 0xdb64688dd9a0edbaeb59628a)) (l 9 0x9a676380cdb6468edbe1638aaeb)) (n 5 (n 32 (l 8 0xefb6f2db64688ddb56aeb28a) (l 9 0xef76f2db646899db568ccaeb28a)) (n 32 (l 9 0xefb6f2e16b764688dd38ae79aeb) (l 10 0xef76f2e16b7646899d8cc38ae79aeb))))))) (n 13 (n 34 (n 5 (l 8 0xb47ebade069bc0296575d28a) (n 7 (l 8 0xeb882069bc02cf396575d28a) (n 48 (l 8 0xeb9cf3de069bd7596575d28a) (l 9 0xeb8cedde069be42d7596575d28a)))) (n 55 (l 9 0xe42db5178c2dae599d6daa2828a) (n 5 (l 9 0xeb60b0ae58dd9a069bb47a2828a) (n 45 (l 9 0xeb8ae58dd9a069be42d75a2828a) (n 2 (l 9 0xeb8ae58dd9a069bd47cf3a2828a) (n 26 (l 9 0xe79eb6d47e30ae599dcf3a2828a) (n 38 (n 58 (l 8 0xd47cf3c30aeba288e36db28a) (l 9 0xe47d76e30cf3aeba288e36db28a)) (n 58 (l 9 0xae58ddd47cf3c30a288206db28a) (l 10 0xe47d76e30ae58ddcf3a288206db28a))))))))) (n 54 (n 55 (l 9 0xc9b696e45e30ae599d38aa2830c) (n 5 (n 26 (l 8 0xae599dc87efbc30a2830c28a) (n 38 (l 8 0xedb8ccc87c30aeba2859628a) (l 9 0xae580c8ddedbc87c30a2859628a))) (n 26 (l 9 0xe47cb3e30ae599d38aefba2830c) (n 50 (n 14 (l 8 0x9a676380cefbe79aeba28596) (n 38 (l 8 0x8ccefbe79c30aeba2859628a) (l 9 0xae580c8ddefbe79c30a2859628a))) (n 14 (l 9 0x9a676380cedbe16e47cf3aeba28) (n 38 (l 9 0xedbc30e168cce47cf3aeba2828a) (l 10 0xae580c8ddedbc30e16e47cf3a2828a))))))) (n 55 (n 48 (l 9 0xe79175a22ae599dc9b69630c28a) (n 5 (l 9 0xaeb8a895169bc825ad99d30c28a) (n 22 (l 9 0xaeb8a895199dc9b38ae79d7530c) (n 37 (l 9 0xe42cb8a226dad75b6d75d30c28a) (l 10 0xe42cb86da4688ab99d38ad75b6d30c))))) (n 5 (n 26 (n 34 (n 2 (l 7 0xb47efbeba96575d30c28a) (l 8 0xc87b70efbeba96575d30c28a)) (n 2 (l 8 0xae599db47efbebaa2830c28a) (l 9 0xc87b70ae599defbebaa2830c28a))) (n 34 (l 9 0xc2d582c876fb46580ceba75d28a) (n 2 (l 9 0x9a676380c96b468edbb47eba28a) (n 17 (l 9 0x9a676380cedbc87b56ebaaeb28a) (n 38 (l 9 0xedbc87c30b568ccebaaeba2828a) (l 10 0xae580c8ddedbc87c30b56ebaa2828a)))))) (n 26 (n 7 (l 9 0xeb8a22ae599d38ac02efbcf330c) (n 14 (l 9 0xe42cb8cedaeb8a899defbd7530c) (n 2 (l 9 0xeb8ceda22ae599defbd7530c28a) (n 34 (n 56 (l 8 0xcedefbe79d7596575d30c28a) (l 9 0xeb9cf2b70efbd7596575d30c28a)) (n 56 (l 9 0xcedae599defbe79d75a2830c28a) (l 10 0xeb9cf2b70ae599defbd75a2830c28a)))))) (n 48 (n 34 (l 9 0xeb91f5edbcb380c96575d59628a) (n 7 (n 38 (l 8 0xedb8ccebacf3aeba2859628a) (l 9 0xae580c8ddedbebacf3a2859628a)) (n 38 (l 9 0xeb9edbcb38ccd75aeba2859628a) (l 10 0xeb9edbcb3ae580c8ddd75a2859628a)))) (n 50 (l 10 0xae59a28dda1180ceb9b5638aefbd75) (n 34 (l 10 0xe79eb85821f5b73edb95180c38a75d) (n 37 (l 10 0xe79eb85821f5b7380c8ddedba2828a) (n 7 (l 10 0x9a676380ceb8edba1138a582cf3aeb) (n 22 (l 10 0x9a676380ceb9edba1138ad75cf3aeb) (l 11 0x9a676380ceb8cededba1138ae42d75aeb)))))))))))))))))))

private theorem c78 : P 1152200144117202341 12 := chk_P d78 1152200144117202341 12 (by decide +kernel)

private theorem c76 : P 1152200144117202349 12 :=
  P_step 1152200144117202349 3 11 555190481496206629 1152200144117202341 (by decide +kernel) (by decide +kernel) c77 c78

private theorem c74 : P 1152763094070623661 12 :=
  P_step 1152763094070623661 49 11 961877979280076205 1152200144117202349 (by decide +kernel) (by decide +kernel) c75 c76

private theorem c72 : P 1152763162790100397 12 :=
  P_step 1152763162790100397 36 11 1080664641874582953 1152763094070623661 (by decide +kernel) (by decide +kernel) c73 c74

private theorem c70 : P 1152763164937584045 12 :=
  P_step 1152763164937584045 31 11 1134466013560208525 1152763162790100397 (by decide +kernel) (by decide +kernel) c71 c72

private def d81 : Cert :=
  n 11 (n 38 (l 8 0xd2e924e2134e5c3cc0a6971c) (n 13 (l 8 0xbaacc35c0a52d38b2c9e771c) (n 42 (l 8 0xe2f48ed040c35c0b2c9e771c) (n 52 (l 8 0xbe99e138e0c35c0b2c92471c) (l 9 0xbeecc35c09e1e24392a44b2c71c))))) (n 13 (n 0 (l 8 0xa694a6aaed38b0a71c1c39c2) (n 38 (n 3 (l 7 0xe38d2ee9ca6951428a082) (l 8 0xeb8d33b97707a6951428a082)) (n 42 (l 8 0x8a27070d7e38d12b0a9c2514) (l 9 0xeb8d334a9b970c7722b0a9c2514)))) (n 38 (n 23 (l 7 0xeb8d33ee984a707902514) (n 56 (l 8 0xcc3ee91dc01438abae451082) (l 9 0xcc050ee9c1c3d2eee92a1902451))) (n 42 (n 10 (l 8 0xe38d12457efb0c77220149c2) (l 9 0x5d148e50089c1c3e2feecd049c2)) (n 0 (n 10 (l 7 0xd2ee240a7a69ec31dc491) (n 18 (l 8 0xe38867902beeb2cec31dc104) (n 56 (l 8 0xb2cec31dca449c2bae45138e) (n 41 (l 8 0xd2e9029e171c1c3b2c45138e) (l 9 0xbee9029e1b2cec31dcd0445138e))))) (n 10 (n 3 (l 8 0xe38ea7902d2e722a69491514) (n 52 (l 7 0xee9ea70a45d18a2707514) (n 28 (l 7 0xee94915eee240a7cf3514) (n 2 (l 8 0xeb8ee94915eecf38a25141c7) (l 9 0xee94915eeea7e24cf38a25141c7))))) (n 52 (l 9 0xeba9e189cbe91c3eec0a43945d1) (n 3 (l 9 0xeb89e189c902bee394491a44b2c) (n 14 (l 9 0xcf3beeeece240a7862707a44451) (n 41 (n 28 (l 8 0xe38867902bae5d1cf3b2c514) (n 33 (l 8 0xbae5d1902ebacf3b2c5141c7) (n 2 (l 8 0xeb8bae5d1cf3b2c8a25141c7) (l 9 0xea7e24bae5d1cf3b2c8a25141c7)))) (n 56 (l 9 0xeecb974528a27079c2cf3514104) (l 10 0xcefeecea70a4862b97452707514104)))))))))))

private theorem c81 : P 943740336823757981 11 := chk_P d81 943740336823757981 11 (by decide +kernel)

private def d83 : Cert :=
  n 11 (n 13 (l 7 0xb6ca6a9a76835c0df771c) (n 38 (l 8 0xca9b6468338e5c0df786171c) (n 41 (l 8 0x9e168338e5c0df7b2c92471c) (n 23 (l 8 0xb6d92a9e1b32df7bef71c69a) (n 45 (l 8 0xaa1683df7cb2bef71c38e000) (l 9 0xcac9e1aa4683df7bef71c38e000)))))) (n 13 (l 9 0xeb7707b69aa68805c3694b0a9c2) (n 58 (n 3 (l 8 0xcb2a6db26bca8a1902514451) (n 44 (l 7 0xbe98a15d169490230c1c7) (n 41 (l 7 0x9a25d169484a90230c1c7) (n 2 (l 8 0xbef9a284a5d1694b47efb30c) (l 9 0xbef9a284ac87b645d1694efb30c))))) (n 3 (n 38 (n 2 (l 7 0xb6986128e500df771c451) (l 8 0xca9b6486128e500df771c451)) (n 10 (l 8 0xb6d92aa720a789c014df7451) (n 41 (l 8 0x9029e171c88050edf7b2c451) (n 2 (l 8 0xb6caa171c88050edf7bef451) (n 33 (l 8 0xcacb6438e500df7bef71c451) (l 9 0xcacaa4b6771c88050edf7bef451)))))) (n 38 (n 7 (l 7 0x6915ce500ee92a190230c) (n 14 (n 41 (l 7 0x691902df786171c30c000) (l 8 0xef7c8292d69186171c30c000)) (n 41 (l 8 0x69a45750084a902df771c30c) (l 9 0x69a457500ef7c8292d84a71c30c)))) (n 41 (l 9 0x6915ce50089c1f72ac8670a430c) (n 7 (n 10 (l 7 0xaa40a75d1694022efb30c) (n 0 (l 8 0xaaa867902eec691bef38e30c) (l 9 0x69a45750eeecaa40a7862bef30c))) (n 10 (l 9 0x69a457500ef7c829ed92a89c30c) (n 0 (n 2 (l 8 0xef7b2daa1691bef71c38e30c) (n 44 (l 8 0x9e1aa4691df7bef71c38e30c) (n 33 (l 8 0xef7b64691cb2bef71c38e30c) (l 9 0xef7aa4b67691cb2bef71c38e30c)))) (n 2 (l 9 0x69a45750eef7b2daa189cbef30c) (n 33 (l 9 0x69a45750eef7b32b64bef71c30c) (l 10 0x69a45750eef7b32aa4b6789cbef30c)))))))))))

private theorem c83 : P 902046855965342861 11 := chk_P d83 902046855965342861 11 (by decide +kernel)

private def d84 : Cert :=
  n 11 (n 47 (n 23 (n 45 (l 7 0xaa1492dc4cb271c69a041) (l 8 0xcac9e1aa4492dc471c69a041)) (n 33 (l 8 0xcacb6448edc468371c041000) (l 9 0xcacaa4b6775c48edc4683041000))) (n 42 (n 23 (l 8 0xe6ccb8b67344dd271c69a041) (n 13 (l 8 0xe6cb6775cdd2683e38041000) (l 9 0xe6ccb8b6775c48edc4683041000))) (n 23 (n 38 (l 8 0xe32a6d90d879cf7d7571c69a) (n 45 (l 8 0xe61e32344dd2d7571c69a041) (n 50 (l 8 0xe619f5492dc492471c69a041) (n 33 (l 8 0x492a44df3d6c92471c69a041) (l 9 0xe24344a52df3e6cd6771c69a041))))) (n 38 (n 50 (l 8 0xb64e61683d40df7aeb71c38e) (n 45 (l 8 0xe7987834e683d40df7aeb71c) (n 13 (n 51 (l 7 0xb9ae79e38d75aeba6971c) (l 8 0xdee683d40e79e38aeba6971c)) (n 51 (l 8 0xe61e24b9ad75aeba6971c38e) (l 9 0xdeee61e24683d40aeba6971c38e))))) (n 45 (n 13 (l 8 0x75cdd2683d40e79e38aeb041) (l 9 0xe61e3275c48edc4683d40aeb041)) (n 50 (l 9 0xe619eb75c48edc4683d40924041) (n 33 (n 55 (l 8 0xb2b683d40a6992471c38e041) (l 9 0xd40cc36aeb2b48ea4492471c041)) (n 55 (l 9 0xe6cae7e2475c34e683d40a69041) (n 13 (l 9 0xe6cae7d40cc36ae75ca52e38041) (l 10 0xe6cae7d40cc36aee2475c48ea44041)))))))))) (n 38 (n 7 (n 13 (l 8 0xbae5eb694eb8033a6928a082) (l 9 0xad745a50eeb884a033ee9b8c902)) (n 13 (n 0 (l 8 0xdeeb69683e42e38aeb71c28a) (n 46 (l 8 0xe38e9cad4cc3e42d75a6928a) (n 58 (l 7 0x694ad70f3b69d7528a082) (n 3 (l 8 0xb69ad4e42e38df7d7571c28a) (l 9 0xdf3b69694ad7e42e38d7571c28a))))) (n 23 (n 50 (l 8 0xef7b64e79e9c69484ad7530c) (n 58 (l 7 0xee9b7369484a902d7530c) (n 33 (l 8 0xefbdf3b69694902d7571c30c) (n 36 (l 8 0xdf3ee9694e79d7571c30c28a) (n 41 (l 8 0xdf3694e42e38d7571c30c28a) (l 9 0xef7ced694e42e38d7571c30c28a)))))) (n 58 (l 9 0xcf2bada7b0cc902ad469184ad75) (n 46 (n 0 (n 33 (l 7 0xa69ec3902aeb71c45138e) (l 8 0xe4293838aa69ec3aeb71c451)) (n 33 (l 8 0xcc3ee9aeb50e902d7571c451) (l 9 0xe42938cc3ee9ad438ad7571c451))) (n 51 (n 20 (l 8 0xe42938ee984ad7571c45130c) (n 33 (l 8 0xee9691902d75aeb71c38e30c) (l 9 0xe42938ee969138ad75aeb71c30c))) (n 20 (n 2 (l 8 0xef7a6d0cce3884ad7571c451) (n 33 (l 7 0xef7a72b640ccd7571c451) (n 41 (l 8 0xe24303e79df7d7571c45128a) (l 9 0xef7e3292d0cce79d7571c45128a)))) (n 2 (l 9 0xef7a6de2169128e0ccd40aeb71c) (n 3 (n 33 (l 8 0xca9b64d40df7aeb71c45138e) (n 36 (l 8 0xca938ad40e79df7aeb71c451) (l 9 0xe32a6d38ad40e79df7aeb71c451))) (n 33 (l 9 0xef7a72b64691d40aeb71c38e30c) (n 41 (l 9 0xe2469138ad40e79df7aeb71c30c) (l 10 0xef7e3292d69138ad40e79aeb71c30c)))))))))))) (n 13 (n 7 (n 43 (l 8 0xeb8033b9aa5275d3cf28a082) (n 0 (l 8 0xaaab9aa52b0a9c2e3875d3cf) (n 42 (l 8 0x694757b0a9c2e388a24923cf) (n 20 (l 8 0xeb8b97a52b0a9c2cf38a23cf) (l 9 0xeb8757b9aa52b0a9c2cf38a23cf))))) (n 58 (n 23 (l 8 0xd6cb73694a522818a23cf082) (n 44 (l 8 0xcc36ae51da528a23cf082041) (n 20 (l 8 0xbada52cc3281d758a23cf082) (n 45 (l 8 0xae2683281d7575d4923cf082) (l 9 0xcc36aeae2a52281d7575d3cf082))))) (n 43 (n 51 (l 8 0x75cb9aa52e42281e38d753cf) (n 46 (l 8 0x75ca52e42281d40e383cf0c3) (l 9 0xdd2a6d75c683e42281d40e383cf))) (n 0 (n 45 (l 8 0x75cdd2683e42281e38aaa3cf) (n 46 (l 8 0xe6c0a775ca52281e383cf0c3) (l 9 0xe6cdd2a6a0a775c683281e383cf))) (n 45 (n 29 (l 8 0xd6add2683e42281e388a23cf) (l 9 0xd6a89c5c3694dd2e42281e383cf)) (n 42 (n 29 (l 8 0xe6c0a7dd2683281e388a23cf) (l 9 0xe6c0a789c5c3694dd2281e383cf)) (n 3 (n 44 (l 8 0xdee4a989c7549c2e383cf041) (l 9 0xe429f5dee4a989c754281e383cf)) (n 29 (n 44 (l 8 0xdf34a9b9a9c2e388a23cf041) (l 9 0xe429f5df34a9b9a281e388a23cf)) (n 44 (l 9 0xdf34a989cb976949c2e383cf041) (l 10 0xe429f5df34a989cb97694281e383cf)))))))))) (n 7 (n 42 (n 14 (l 8 0xe2feec6919c288075d30c104) (n 0 (l 8 0xe2feec69148c2849c275d3cf) (n 10 (n 17 (l 7 0x7549c2efbe388a23cf30c) (l 8 0x69475748c9c2efbe388a23cf)) (n 17 (l 8 0xe2feec7549c28a23cf30c104) (l 9 0xe2feec69475748c9c28a23cf104))))) (n 14 (n 47 (l 8 0xeec9e70a485d69188030c104) (l 9 0xeece240a7ae203385d691b8ca44)) (n 43 (n 18 (l 8 0xeb803385db9a284902efb3cf) (l 9 0xeb8033ee910a85d691b8c9023cf)) (n 0 (n 10 (l 8 0xbae69148ca7be240a775d3cf) (l 9 0x69148cbafeece240a785da443cf)) (n 33 (n 41 (l 8 0x5d1694b8c902ebacf3b2c3cf) (n 46 (l 8 0xeec491902ebacf35143cf104) (l 9 0xcefeec5d169448c902eba3cf104))) (n 47 (n 17 (l 8 0xeecea70a47548a23cf30c104) (l 9 0xeecea70a469475748c8a23cf104)) (n 17 (n 2 (n 4 (l 7 0xeb8eec754b8ccf38a23cf) (l 8 0xeb8ee9754b8cb0acf38a23cf)) (n 4 (l 8 0xeecea7e24754b8ccf38a23cf) (l 9 0xee9ea7e24754b8cb0acf38a23cf))) (n 41 (n 46 (l 8 0xe38ea7902754b0acf38a23cf) (n 2 (l 8 0xeb8694757b0acf38a23cf30c) (l 9 0xea7e24694757b0acf38a23cf30c))) (n 46 (n 2 (l 8 0xeb8eec754284cf38a24923cf) (l 9 0xeecea7e24754284cf38a24923cf)) (n 2 (l 9 0xeb8eec69475748c284cf38a23cf) (l 10 0xeecea7e2469475748c284cf38a23cf))))))))))) (n 42 (n 10 (n 3 (n 2 (n 0 (l 6 0x75cdf7491e38b6d3cf) (l 7 0x89c754df7491e38b6d3cf)) (n 0 (l 7 0xe32b6775cdf7491e793cf) (l 8 0xe32b6789c754df7491e793cf))) (n 0 (l 8 0xe42cb8ef79ed75c69148c3cf) (n 2 (n 17 (l 7 0xef789c754e38b6d3cf30c) (l 8 0xef789c69475748ce38b6d3cf)) (n 17 (l 8 0xef7e32b6789c754e793cf30c) (l 9 0xef7e32b6789c69475748ce793cf))))) (n 23 (n 44 (l 8 0xe2f89c69448cdc49c23cf041) (n 2 (l 8 0xe2f89c69448cdc4ec1b6d3cf) (l 9 0xe6fe32b6789c69448cdc4ec13cf))) (n 18 (n 44 (n 20 (l 7 0xe2f89c9c23cf1040c3041) (l 8 0xe2f75c6839c28803cf104041)) (n 2 (n 20 (l 7 0xe2f89c0c3ec1b6d3cf104) (l 8 0xe2f75c683ec1880b6d3cf104)) (n 20 (l 8 0xe6fe32b6789c0c3ec13cf104) (l 9 0xe6fe32b6775c683ec18803cf104)))) (n 20 (n 44 (l 8 0xe2f89cdc43039c24513cf041) (n 2 (l 8 0xe2f89cdc4303ec1b6d4513cf) (l 9 0xe6fe32b6789cdc4303ec14513cf))) (n 44 (l 9 0xe2f75c6913ce0ccdc49c2880041) (n 2 (l 9 0xe2f75c6913ce0ccdc4ec1880b6d) (l 10 0xe6fe32b6775c6913ce0ccdc4ec1880))))))) (n 47 (n 14 (n 59 (l 8 0xc8292d9e175c69188030c104) (n 2 (l 8 0xb6c86175c6910ccdc4880041) (l 9 0xcacb649e175c6910ccdc4880041))) (n 0 (n 59 (l 8 0xc8292d9e175c69148c3cf104) (n 2 (n 18 (l 7 0xb6c86175c6833cf104041) (l 8 0xb6c86175c6910ccdc43cf041)) (n 18 (l 8 0xcacb649e175c6833cf104041) (l 9 0xcacb649e175c6910ccdc43cf041)))) (n 3 (n 39 (l 8 0xcac89c754491dc49243cf041) (n 28 (n 2 (l 7 0xb6c491dc48615143cf041) (l 8 0xcacb64491dc48615143cf041)) (n 55 (l 8 0xcb2b2d9028a17544513cf041) (n 2 (l 8 0xb6c8a1754491eba3cf104041) (l 9 0xcacb648a1754491eba3cf104041))))) (n 29 (n 55 (l 8 0xcacb670a46918a23cf30c041) (n 2 (l 8 0xb6c69148cec1eba8a23cf104) (l 9 0xcacea7b6469148cec18a23cf104))) (n 39 (l 9 0xcac89c5d169448cdc4ec19243cf) (n 55 (n 2 (l 8 0xb6c86189c5d16943cf30c041) (l 9 0xcacb6486189c5d16943cf30c041)) (n 17 (n 44 (l 8 0xe9c8a19025143cf30c104041) (l 9 0xc8292de9c8a1ec15143cf30c104)) (n 44 (l 9 0xe9c8a169448c9025d73cf104041) (l 10 0xc8292de9c8a169448cec15d73cf104))))))))) (n 23 (n 44 (n 55 (n 33 (l 7 0x694902a6971c3cf30c041) (l 8 0xe240a789c694a693cf30c041)) (n 33 (l 8 0xe9c69448ca44902cf33cf041) (n 58 (l 8 0x69448ca44902cf38a23cf041) (l 9 0xe240a789c69448ca44cf33cf041)))) (n 33 (n 41 (l 8 0xdf3e9c694902d753cf30c041) (n 55 (l 8 0xc8292d694d7571c3cf30c041) (n 2 (l 8 0xcede9c69448cec1d753cf104) (l 9 0xcf2b64e9c69448cec1d753cf104)))) (n 41 (n 58 (l 8 0x694902281d75cf38a23cf30c) (l 9 0xe429389f5df389c6942813cf30c)) (n 55 (l 9 0xe42cb892d9f589c6942813cf30c) (n 2 (l 9 0xeb8ced72269448cec1284d753cf) (n 58 (l 9 0xcf2b6469448cec1284d758a23cf) (n 45 (l 9 0xe3289c69448cec1284e79d753cf) (l 10 0xcf2d67e2489c69448cec1284e793cf)))))))) (n 44 (n 58 (n 26 (l 8 0x8a285d48ca44902cf33cf041) (l 9 0xcc332e8a1754491a449023cf041)) (n 18 (n 33 (l 8 0x500cc36ae90271c3cf104041) (n 0 (l 8 0xe240a775cbae6833cf104041) (l 9 0xcc36aee240a751d7223cf104041))) (n 20 (n 33 (n 55 (l 7 0x303902a6971c4513cf041) (l 8 0xcc332ea4490271c4513cf041)) (n 55 (l 8 0xe240a789c303a694513cf041) (l 9 0xcc332ee240a789ca444513cf041))) (n 33 (l 9 0xdee1293036913ce902cc071c041) (n 3 (l 9 0xdee129e240a775c3ce880451041) (l 10 0xdf3129e240a702271d6913ceb8c041)))))) (n 58 (n 41 (n 26 (l 8 0xae285d902281d75cf33cf30c) (n 33 (l 8 0xcc332ead4902d754513cf041) (l 9 0xcc332eae251d902281d754513cf))) (n 3 (n 10 (l 8 0xcb2bad902ae251d491d753cf) (n 2 (n 20 (l 7 0xbad8a1491d753cf104041) (l 8 0xbadae285d491d753cf104041)) (n 20 (l 8 0xcaeb648a1491d753cf104041) (l 9 0xcaeb64ae285d491d753cf104041)))) (n 46 (n 10 (l 8 0xae251d491902efbd75cf33cf) (n 20 (l 8 0x8a1491902ec1d75cf33cf104) (l 9 0xae285d491902ec1d75cf33cf104))) (n 10 (n 20 (n 2 (l 7 0xced45148cefbd758a23cf) (l 8 0xcf2b6445148cefbd758a23cf)) (n 2 (l 8 0xcedae269148cefbd7575d3cf) (l 9 0xcf2b64ae269148cefbd7575d3cf))) (n 20 (n 2 (l 8 0xced8a145148cec1d753cf104) (l 9 0xcf2b648a145148cec1d753cf104)) (n 2 (l 9 0xcedae285d69148cec1d753cf104) (l 10 0xcf2b64ae285d69148cec1d753cf104))))))) (n 33 (n 18 (n 51 (l 8 0xb9a52b902ec1d7571c3cf104) (n 20 (n 2 (l 7 0xbad0c3ec1d7571c3cf104) (l 8 0xcaeb640c3ec1d7571c3cf104)) (n 46 (l 8 0x9020c3ec1d40aeb71c3cf104) (l 9 0xc8292d683ec1d40aeb71c3cf104)))) (n 46 (l 9 0xd4052b38fa44cc3902ec171c451) (n 51 (l 9 0xad469138fa44902ec1d7571c30c) (n 20 (n 41 (l 8 0x303902df7d7571c4513cf041) (l 9 0xc8292ddc4303ec1d7571c4513cf)) (n 41 (l 9 0x6913ce0cc902d40df7aeb71c041) (l 10 0xc8292d6913ce0ccdc4ec1d40aeb71c)))))) (n 18 (n 0 (n 2 (l 8 0xbad75c683ec1284e38aeb3cf) (n 45 (l 8 0xe3275c683ec1284e79aeb3cf) (l 9 0xcaeae7e2475c683ec1284e793cf))) (n 2 (n 3 (n 10 (l 7 0xaeb89c754bade38d753cf) (n 20 (l 7 0xbad89ce38d753cf104041) (l 8 0xbadae271de38d753cf104041))) (n 20 (l 8 0xcf3b6e89cec1284e38d753cf) (l 9 0xcedae271db9aec1284e38d753cf))) (n 45 (n 20 (l 8 0xe3289c104281ec3e79d753cf) (l 9 0xe32ae271d683ec1284e79d753cf)) (n 3 (n 43 (l 8 0xcaee2475c104281e79d753cf) (l 9 0xcaed67e2489c754104281e793cf)) (n 20 (l 9 0xcf3caed67e2489cec1284e793cf) (l 10 0xcf2d67e24ae271db9aec1284e793cf)))))) (n 20 (n 45 (n 59 (l 8 0xe42cb889c284d754513cf30c) (l 9 0xe42cb889cdc4303281d754513cf)) (n 50 (n 59 (l 8 0xd6789c284e799244513cf30c) (l 9 0xd6789cdc4303281e799244513cf)) (n 55 (l 9 0xe429389f589c303281a694513cf) (n 2 (n 3 (l 8 0x89ca44281e38d75bae4513cf) (n 1 (l 8 0x89cb8ca44e38d75cf34513cf) (l 9 0xee989cb8c10ae38d75cf34513cf))) (n 3 (l 9 0xd67e2489ca44281e79bae4513cf) (n 1 (l 9 0xd67e2489cb8ca44e79cf34513cf) (l 10 0xee9d67e2489cb8c10ae79cf34513cf))))))) (n 45 (n 3 (l 9 0xe42cb8d408ab71d3cedc4281451) (n 10 (l 9 0xe42cb8ef7d408ab71d6913cf30c) (l 10 0xe42cb8d408ab71d6913cedc4ec130c))) (n 50 (n 3 (n 10 (n 34 (l 7 0xd67e79df792475d4513cf) (l 8 0xae775cd40e79df79244513cf)) (n 34 (l 8 0xd673cedc4e7992475d451041) (l 9 0xae775c3cedc4d40e79924451041))) (n 10 (n 34 (l 8 0xef7d67691e7992475d3cf30c) (l 9 0xef7ae775c691d40e799243cf30c)) (n 34 (l 9 0xd676913cedc4ec1e7992475d30c) (l 10 0xae775c6913cedc4ec1d40e7992430c)))) (n 3 (n 2 (l 9 0xdeed408ab12971d3ce281e38451) (n 4 (n 34 (l 8 0xd67e243cee79bae75d451041) (l 9 0xae7e2475c3ced40e79bae451041)) (n 34 (l 9 0xdeed67e243ce281e79a6975d451) (l 10 0xdeeae7e2475c3ce281d40e79a69451)))) (n 55 (n 2 (l 9 0xd408ab71d6913ce281e38a6930c) (n 34 (l 9 0xd67e246913ce281e79a6975d30c) (l 10 0xae7e2475c6913ce281d40e79a6930c))) (n 0 (l 10 0xefba44281e429389eb75c69138fb8c) (n 2 (n 10 (l 9 0xee9ae271d691b8ce38d75cf33cf) (l 10 0xae271d6913ceb8ca44ec1e38d75cf3)) (n 10 (l 10 0xee9d67e24ae271d691b8ce79cf33cf) (l 11 0xd67e24ae271d6913ceb8ca44ec1e79cf3)))))))))))))))))))

private theorem c84 : P 1129557802521918623 12 := chk_P d84 1129557802521918623 12 (by decide +kernel)

private theorem c82 : P 1134061402149289119 12 :=
  P_step 1134061402149289119 52 11 902046855965342861 1129557802521918623 (by decide +kernel) (by decide +kernel) c83 c84

private theorem c80 : P 1134624352102710431 12 :=
  P_step 1134624352102710431 49 11 943740336823757981 1134061402149289119 (by decide +kernel) (by decide +kernel) c81 c82

private def d86 : Cert :=
  n 7 (n 26 (n 14 (l 7 0xee9a240b6d2be21cc030c) (n 56 (l 7 0xcc05ebefba6834cd8228a) (l 9 0xeb6ee9a240b0017af434c84acc5))) (n 13 (n 0 (l 8 0xd34af1ba8a6378ae05d826db) (n 40 (l 8 0xe38eb6c02173d2b5db78a8e3) (l 9 0xeb8173c02d94af1d2ea635db78a))) (n 23 (n 56 (l 7 0xefba63331a1478ad82cf3) (n 36 (l 8 0xee9ebad94c4c84ad34cc5c30) (l 9 0xc4c8e9a14dba0b0ede2a1d34cc5))) (n 56 (l 9 0xb8cc6b8e9cc050e29eedba11d82) (n 40 (l 9 0x85bede28e173c00eb6d2b0968cc) (n 14 (l 9 0xc6bd2e323a7b91e6e1096d91cc0) (n 0 (n 36 (l 8 0xd34af1b8cee9d9184a596145) (l 9 0xc6bd2e323a7b6e178a582d91145)) (n 2 (n 12 (l 8 0x78a85bee9d34ad4cc5eba451) (n 43 (l 8 0xefb6e178aa63cc5ebabae451) (n 59 (l 8 0xd2e84acc5ebac718e3514451) (l 9 0xd2ea6378a85bcc5ebac71514451)))) (n 12 (n 27 (l 8 0xebad94af447078acc5a69596) (l 9 0xebad94af4470ee97a42a1cc5596)) (n 27 (l 9 0xebad94af1470d2ea6378acc5596) (n 30 (l 9 0xebad94af1470d2ea63cc5861596) (l 10 0xebad94af1470d2eee98e484acc5596)))))))))))) (n 26 (n 56 (n 11 (l 8 0xdadd40cf75eba6838de7971c) (n 0 (l 8 0xef7e42dada6834c38aaeb71c) (l 9 0xef7cede42db5a68ad734c38a71c))) (n 2 (n 14 (l 8 0xef7d40cedd2ba6886171c30c) (l 9 0xef7d2b5c0d45ceda68e9c34c84a)) (n 14 (n 51 (l 7 0xdb5ee9a24e612ccaeb71c) (l 9 0xef7dad928a72d2be612ccd4071c)) (n 51 (l 9 0xefba6890d30beb984adb5730ad7) (n 58 (l 9 0xee9c8da24308b70d34ad784ad45) (n 13 (n 53 (l 8 0xb6da68c1cad72cae79df7208) (l 9 0xdadd2ba685c0c1ce452cadf7208)) (n 11 (n 45 (n 52 (l 7 0x5c0df7cb2a2886171c208) (l 8 0xd405ebe61df7cb2a2871c208)) (l 9 0xd2b5c0d76ca9a24e61c1cdf7208)) (n 41 (l 9 0xd2be455c0d76c1c84a308df7924) (n 53 (l 9 0xef7b6d928c1cad720ce7984acb2) (l 10 0xef7dadd2b9285c0c1c20c84ae45cb2)))))))))) (n 2 (n 23 (n 49 (l 8 0xefb36178ae34cc5a63e9c514) (n 41 (l 8 0xd34d45cf7e2129ee9c34c514) (l 9 0xef78cc36178ae34d45cede9ca14))) (n 40 (n 51 (l 8 0xeb884d38aede6dc323d75aeb) (n 58 (l 7 0xedb84d78ad2b323d45b6d) (n 13 (l 7 0xd2bde371b78ae05d40b6d) (l 9 0xe2114e29eef7d2b6dc8ccd40b6d)))) (n 51 (n 13 (l 7 0xeb8d71a6371bad478abae) (n 10 (l 8 0xefb6dceb8d71a6332ead4451) (l 9 0xe216dce8e52bc7532e8e9ede451))) (n 59 (n 14 (l 8 0xd34badc6b323e21d4071c451) (l 9 0xd74badc6be05500323e9c84a451)) (n 12 (n 58 (l 7 0xb6978a85bd34ad4d45451) (n 5 (l 8 0xd2bb6986129e6dc500df7451) (l 9 0xd2bb69e21d4050e29e6dcdf7451))) (n 14 (n 49 (l 8 0xd2ea63e216dc79e4510c3000) (n 52 (l 8 0xde3a6d8616dc79e4510c3000) (n 27 (n 35 (l 7 0xbadd40e38aeb79e4510c3) (l 8 0xdeeb69d40e38aeb79e4510c3)) (n 35 (l 8 0xbade21d40aeb79e71c4510c3) (l 9 0xdeeb69e21d40aeb79e71c4510c3))))) (n 33 (n 49 (l 8 0xd2ea63e9c01479e4511450c3) (n 0 (n 46 (l 7 0xa63aeb79e71c4511450c3) (l 8 0xde3a6dd2b79e71c4511450c3)) (l 9 0xde3a6dbb4e9cad4d4579e4510c3))) (n 49 (l 9 0xd2ea63eba71b01444d78ae050c3) (n 52 (l 9 0xebade3a6d71b01444d78a1450c3) (l 10 0xbada63dfae05d4052b71b44d78a0c3)))))))))) (n 51 (n 13 (n 58 (l 7 0xd71ad4a2ea635db78ac30) (l 9 0xdb5c6b528b97e5e2ca6dcc38a63)) (n 11 (n 23 (l 7 0xa698e4a31e21e5ed76c1c) (l 9 0xe5e93885b716db58e9a2ec6bc0e)) (n 23 (l 9 0xeb9e247bba68c1cc75d948cc84a) (n 40 (l 9 0xeb9e21c0e29eedb716db58ccaeb) (n 56 (l 9 0xefb7b928e52bc75a6332e6dcd91) (n 14 (l 9 0xa63ede91be6132ed75c6b716d91) (n 27 (l 9 0xe79eb6d71ad447032e8e978a596) (l 10 0xeb6d71e5eee9923ad484a47032e716)))))))) (n 56 (n 23 (n 49 (l 7 0xa63db650b29eecd71c659) (n 59 (l 8 0xd75dad5288cce7971c65928a) (l 9 0xe5e28b528de3a6ddb530d71c659))) (n 49 (n 59 (l 7 0xd9138a500bae8e371c659) (l 9 0xa6338d44b29e71bd83500bae659)) (n 59 (n 20 (l 8 0xbad323e79d7571c65945128a) (n 46 (l 8 0xd9138ad40e79aeb8e371c659) (l 9 0xdad4688cc38ad40e79aeb71c659))) (n 20 (n 12 (l 8 0xb6971be7978adf7d75659451) (n 30 (l 8 0xdf7bada6371b44dd756590c3) (n 35 (l 8 0xbad71b44de79d7565928a0c3) (l 9 0xdeeb6971b44de79d7565928a0c3)))) (n 12 (n 54 (l 8 0xa68e5e71b28edf7aeb659000) (l 9 0xb69e5e71ba1128ed40df7aeb659)) (n 17 (n 10 (n 35 (l 7 0xbad71bd40e79aeb6590c3) (l 8 0xdeeb6971bd40e79aeb6590c3)) (n 35 (l 8 0xbade5e71bd40aeb65938e0c3) (l 9 0xdeeb69e5e71bd40aeb65938e0c3))) (n 10 (n 40 (l 8 0xdadde371bd40e79aeb65934d) (n 45 (l 8 0xde371bd40e79aeb65934d0c3) (l 9 0xdee8e971bd83d40e79aeb65934d))) (n 40 (l 9 0xdadde3e5e71b38dd40aeb6592cb) (n 45 (l 9 0xde3e5e71b38dd40aeb6592cb0c3) (l 10 0xdee8e9e5e71b38dd83d40aeb6592cb)))))))))) (n 13 (n 58 (n 40 (l 7 0xc2dd2b5db78ad458e3208) (l 9 0xd2eb71a63c035dbad478ad45208)) (n 49 (n 23 (l 8 0xa63c1cd9478a2c5d34659208) (n 11 (l 8 0xd2ea6371bd83c0079e659208) (n 48 (l 8 0xd2ea63d9478a6db659208145) (l 9 0xd2ea6371b78ad83500659208145)))) (n 20 (n 46 (l 8 0xe79175a6371b78ac03659208) (n 48 (l 8 0xe74d45df78e96d778a659208) (l 9 0xe74d45de3a6d71b78a5c3659208))) (n 23 (n 5 (l 8 0xdadde3a68c1c78ad34659208) (l 9 0xd74dadde3a68e5ec1c28b659208)) (n 45 (n 5 (l 8 0xd2bde371b78aa03659208000) (l 9 0xd2bde3e5e71b28ba03d40659208)) (n 52 (l 9 0xde3a680f671b78a2c5c00659208) (n 3 (n 5 (l 8 0xdee8e971b78aaeb659208000) (l 9 0xdee8e9e5e71b28bd40aeb659208)) (n 5 (n 28 (n 35 (l 7 0xba878adb6aeb659208000) (l 8 0xdeea2978adb6aeb659208000)) (n 35 (l 8 0xba878ac00db6aeb6db659208) (l 9 0xdeea2978ac00db6aeb6db659208))) (n 0 (n 10 (n 35 (l 7 0xba871be79db6aeb659208) (l 8 0xdeea2971be79db6aeb659208)) (n 35 (l 8 0xba8e5e71bdb6aeb6592cb208) (l 9 0xdeea29e5e71bdb6aeb6592cb208))) (n 10 (n 28 (l 8 0xdf7ba8a63db5e79aeb659208) (n 35 (l 8 0xdb5ba8e79c30aeb6db659208) (l 9 0xdb5deea29e79c30aeb6db659208))) (n 28 (l 9 0xdf7ba8a63db5e5eaeb6592cb208) (n 35 (l 9 0xdb5ba8e5ec30aeb6db6592cb208) (l 10 0xdb5deea29e5ec30aeb6db6592cb208))))))))))))) (n 23 (n 49 (l 9 0xa6391e2a1c1ce99d94ec82c5d34) (n 11 (n 36 (l 8 0xdb6d74ca9e61c1cdf7659208) (l 9 0xd74dadde3a68c9ee61c1c659208)) (n 30 (n 54 (l 8 0xde3a68c1c308d34861659145) (l 9 0xde3a6dc1ce99a14308d34d45861)) (n 41 (l 9 0xe74d45c1cdf7e99d9484a308924) (n 58 (l 9 0xefb20c8e4b70a1484ad34d45cb2) (n 35 (l 9 0xe74d45dad528c1c84aec8cb2659) (n 45 (l 9 0xe74d45ef7a1420c84acb271c659) (l 10 0xe74d45ef7d94a24c1c20c84acb2659)))))))) (n 49 (n 11 (l 9 0xd2ea6385b91e716388d83c00659) (n 14 (l 9 0xd2ea6385b91e716ec3d91659000) (n 59 (l 9 0xdb6470500d2e923e9971684a145) (n 28 (l 9 0xd2ea6391e2a1448d83500659145) (n 54 (n 36 (l 8 0xd2e84ac00a69659596208145) (l 9 0xd2ea6378a85bc00659596208145)) (n 0 (n 36 (l 8 0xd2e84a448a696595961450c3) (l 9 0xd2ea6378a85b4486595961450c3)) (n 36 (l 9 0xd2ee9984a448c03a69596514145) (l 10 0xd2ea6378a85be99448c03596514145)))))))) (n 58 (n 40 (l 9 0xcb26e178ad2bec8323c30b56d45) (n 45 (l 9 0xcb26e178aec3323d34ad4211d45) (n 59 (l 9 0xd34cb2b8c8e4ad4c1184ad45596) (n 12 (l 9 0x9246e178aca9d34ad4c11d45596) (l 10 0xa63c9e91b84abb4ad4448d45c03596))))) (n 59 (n 20 (l 9 0xe74d45b648ccbb259cc1184a659) (n 45 (n 5 (l 8 0xd2ba118cc84acb271c659000) (l 9 0xd2be61a1128e8ccd40cb271c659)) (n 46 (l 9 0xe6128e175d91c00923716aeb659) (n 48 (l 9 0xe45d76d2ba248cc84acb2659596) (n 53 (l 9 0xe61716924a1128e8cccb2aeb659) (n 57 (l 9 0xd91a247168cc38acb2aeb659000) (l 10 0xd2bd91a247168cc84a385cb2659000))))))) (n 20 (n 45 (l 9 0xe74d4584a7b2de36dc448303659) (n 12 (n 27 (l 8 0xe74d45c1178adf7a69659596) (l 9 0xe74d45ca984a7a4716c11df7659)) (n 27 (l 9 0xe74d45bb78e978a448c03659596) (n 30 (l 9 0xdf7bb48e9716448d45c03861659) (l 10 0xe74d45bb7ca98e471684a448c03659))))) (n 45 (n 5 (n 12 (l 8 0xd2bc9e2a16dca11df7659000) (l 9 0xd2bde3c9e2a16dc448a03659000)) (n 10 (n 12 (l 8 0xe79d2bcb26dca11d40df7659) (l 9 0xe79d2bde3cb26dc448a03d40659)) (n 12 (l 9 0xd2bc9ee616dca11d40df765938e) (l 10 0xd2bde3c9ee616dc38844ba03d40659)))) (n 12 (n 27 (n 53 (l 8 0xe5e28ec11a29df7aeb659596) (n 14 (l 8 0xd2bd91a29e5edf7659596000) (l 9 0xd2bd91a2978ae45c00df7659596))) (n 30 (n 48 (l 8 0xd2ba68db6d45df7861659596) (l 9 0xd2bd91a29716385d40df7861659)) (n 48 (l 9 0xe45d76d2bca9a2484adf7659596) (n 53 (l 9 0xca9e61716924a1128edf7aeb659) (n 40 (n 57 (l 8 0x71638adf7db6cb2aeb659000) (l 9 0xd2b71684a385df7db6cb2659000)) (n 57 (l 9 0xca9716d9138adf7aeb924659000) (l 10 0xd2bca9716d9184a385df7924659000))))))) (n 17 (n 27 (n 52 (l 8 0xdf78e978a3856595960c3000) (n 5 (l 8 0xdee8e978aaeb6595960c3000) (l 9 0xdee8e9e5e28ed40aeb6595960c3))) (n 30 (l 9 0xdeed2b8e9716385d408616590c3) (n 52 (l 9 0xca9df78e471684a3856590c3000) (n 5 (l 9 0xdeeca98e471684aaeb6590c3000) (l 10 0xdeeca98e4e6171628ed40aeb6590c3))))) (n 5 (n 27 (n 3 (l 8 0xdeed2b8e978a659596208000) (n 46 (l 8 0xa6378ac00db6aeb659596208) (l 9 0xd2bde3a6878ac00db6659596208))) (n 40 (l 9 0xd2bde3c9e2a1716c00db6659208) (n 30 (l 9 0xdeed2b8e9716d83c00861659208) (l 10 0xdeed2bca98e471684ad83c00659208)))) (n 10 (n 40 (l 9 0xdb5030e79d2bde3c9b716659208) (n 52 (l 8 0xca96e48f7716d83c00659208) (n 27 (n 0 (l 8 0xdee8e9d83e79aeb659596208) (l 9 0xdb50f0dee8e9e79aeb659596208)) (n 35 (l 9 0xd75d83c00cae716e79aeb659208) (n 48 (l 9 0xdb5deeca9e79aeb924659596208) (l 10 0xdeeca9716d83d40e79aeb924659208)))))) (n 27 (n 52 (l 9 0xde3a680f6388c0079e6595962cb) (n 3 (l 9 0xdee8e9e5e388d40aeb6595962cb) (n 0 (n 35 (l 8 0xba8e5e388db6aeb6595962cb) (l 9 0xdeea29e5e388db6aeb6595962cb)) (n 14 (l 9 0xdf7ba8a63db5e5eaeb6595962cb) (n 35 (l 9 0xdb5ba8e5ec30aeb6595962cb208) (l 10 0xdb5deea29e5ec30aeb6595962cb208)))))) (n 40 (l 10 0xdb5030d2bde3c9ee617163886592cb) (n 48 (n 52 (l 9 0xca97a48f7db68616595962cb208) (n 30 (l 9 0xdb5dee8e9aeb8616595962cb208) (l 10 0xdb5deeca98e4e61aeb6595962cb208))) (n 52 (l 10 0xca97a48f7716388d838616592cb000) (n 30 (l 10 0xdee8e9716388d83d40aeb8616592cb) (l 11 0xdeeca98e4e61716388d83d40aeb6592cb)))))))))))))))))))))

private theorem c86 : P 1152757790634311085 12 := chk_P d86 1152757790634311085 12 (by decide +kernel)

private def d88 : Cert :=
  n 14 (n 34 (n 36 (l 8 0xd33beea44eec0c79e7596451) (n 41 (l 8 0xcf3d2ee160a70c7b2c6db451) (l 9 0xcefbaae16eec0a76c4d200c7451))) (n 36 (n 51 (l 7 0xeec9e1a44d912c7716bae) (n 7 (l 8 0xd34bafa44eec9e1d91596000) (n 59 (l 7 0xbee9e1716d04d91659000) (n 4 (l 8 0xbee9e171644bb2c6590c3000) (l 9 0xd2ebe99e171644bd83b2c659000))))) (n 41 (n 2 (l 8 0xd2ee216dc1c3cc0b2c79e451) (n 7 (l 7 0xd2e9de85be16d91cc0b2c) (n 51 (l 8 0xe3885b7169dedb644bbaeb2c) (n 33 (l 8 0xd2e71644bd83b2c79e659000) (l 9 0xd2e9dee1671b44bd83b2c659000))))) (n 51 (n 2 (l 8 0xb23e38860ede7076c4bae451) (l 9 0xb239deedb860e167072d1d84bae)) (n 2 (n 27 (l 8 0xbaab23e38d201c379e451000) (n 52 (l 8 0xb23aa179eec31dcbef451000) (n 33 (l 8 0xbeeb2379eec31dc451104000) (l 9 0xe2fbaab2381c1c3ede451104000)))) (n 27 (l 9 0xe16aaeb23d209de44bd831d9000) (n 7 (n 33 (l 7 0xbeeb23eded04d91596000) (n 52 (l 7 0xefbb239dea96d91bef000) (n 22 (l 8 0xefbb239debee451d84820000) (l 9 0xefbb239dee2fbaa451d84820000)))) (n 33 (l 9 0xbeeb2344bd04d83ede716659000) (n 52 (n 59 (l 7 0x9e3aaa59cd91bef659000) (l 9 0xb239deaaa59c44bd83bef659000)) (n 59 (l 9 0xe38beea969e3720451d84659000) (n 22 (l 9 0xbeeb239de44b104d83820659000) (l 10 0xe2fbaab239de81c44b104d83659000)))))))))))) (n 11 (n 36 (n 51 (l 7 0xdb61294967305ee9e1b2c) (n 4 (l 8 0xbee9e10c35c0c1c592b2c659) (n 23 (l 8 0xd12a6f9e1c1cdb6b2c659208) (n 18 (l 8 0xbee9e1d8371cc00b2c659208) (l 9 0xd2ebe99e1716d83c00b2c659208))))) (n 33 (n 51 (l 7 0xdb61294967305ee8ec79e) (n 4 (l 8 0xbeeb230c35c0c1c59279e659) (n 23 (l 8 0xd12a6f8ecc1cdb679e659208) (n 18 (l 8 0xbeeb23d8371cc0079e659208) (l 9 0xd2ebe98ec716d83c0079e659208))))) (n 41 (n 23 (l 8 0x9dec1cd34e08cd9db6b2c34d) (l 9 0xd2e9de71be08d83c00cd958db2c)) (n 51 (l 9 0xbae95c817c386d258d136b239de) (n 22 (l 9 0xd83c0096eb23d209debdb108659) (n 4 (n 48 (l 7 0xbefba5b235e09de659492) (l 9 0x81c9435c0e2fbaab239de659492)) (n 23 (l 9 0xc2a725b239ded12bcde08db6659) (n 48 (l 9 0xba5b23d209de49bbcddb6659208) (n 37 (l 9 0xb23d209de49bbcde08db6aaa659) (n 47 (l 9 0xb239de81cd12d83aaa659208000) (n 52 (l 9 0xb239de71bd83aaa65934d208000) (l 10 0xbaab239de81c6d2e08d8365934d000)))))))))))) (n 33 (n 51 (n 54 (l 7 0xeeca6391e4965eec30707) (n 22 (n 35 (l 7 0xedec11ebabae5141c7104) (l 8 0xeec7a4c11a44ebabae5141c7)) (n 41 (l 8 0xbae5d1c0291eeba707b2c514) (n 17 (l 8 0xb23edeeba707902bae514104) (n 28 (l 7 0xb23edeb97902514492104) (n 36 (l 8 0xeecb97ebac305144921c7104) (l 9 0xb23edeb97c02eba5144921c7104))))))) (n 2 (n 41 (l 8 0xd2ee9c0141c35d1b2c79e145) (l 9 0xe9c1c35d14b4bafb23ede014105)) (n 3 (n 4 (l 7 0xbeeb2391ee99716014491) (n 18 (l 8 0xbeeb2391e71ce99014208145) (l 9 0xd2ebe98ec91ee99716014448145))) (n 4 (n 0 (l 7 0xefbb2391ebee647716491) (n 28 (l 8 0xefbb2391ebefb97452659514) (n 17 (l 8 0xefbb2391ebeeeba647596514) (n 22 (l 8 0xefbb2391ebeeeba647c30514) (n 25 (l 8 0xefbb2391ebefb97c30514492) (n 30 (l 8 0xb23befb97ebac305144921c7) (l 9 0xeec8e4befb97ebac305144921c7))))))) (n 17 (n 28 (l 8 0xefbb2391ea6fbb4500659145) (n 35 (l 8 0xd34bafedeeba014647596145) (l 9 0xd2ebe9eec7a4eba014647596145))) (n 0 (n 41 (l 8 0xd2e91e7166591c8db6b2c145) (l 9 0xbeeb2391ed1259cec81d9db6145)) (n 28 (l 9 0xd12a6f8ec91eb97d94ec8659145) (n 41 (l 9 0xd2e91ee995d6d941c8c30b2c145) (n 46 (l 9 0xefbb2391e20767ad94592c30145) (n 59 (l 9 0x923d12597ebad94647c30bef145) (l 10 0xb2391ee99d12597d941c8c30bef145))))))))))) (n 36 (n 51 (n 28 (l 7 0xb2cee92844915eed949e7) (n 54 (l 7 0xee94965eeb0ac309e71c7) (n 17 (n 4 (l 7 0xeecea7bae8a25965141c7) (l 8 0xee9ea7b0abae8a25965141c7)) (n 41 (l 8 0xea7bae5d6b0ac308a25141c7) (l 9 0xeecea7b97592284c308a25141c7))))) (n 4 (l 9 0x89c647c035d6452bafeecea7014) (n 0 (n 7 (l 8 0xefba6fb0abb4d914969e7145) (n 18 (l 8 0xbee2acd83ec89e771c659145) (n 59 (l 7 0xd2e716d91bca9e7659145) (l 9 0xd2eb0abe9716448d839e7659145)))) (n 3 (n 18 (l 8 0xbee2ac71c899ea7514208145) (l 9 0xd2eb0abe9ea7662716448514145)) (n 17 (n 28 (l 8 0xefba6fb0abb49e7659514145) (n 25 (l 8 0xefba6fb0abb49e7596514145) (n 47 (l 8 0xeecea7d348a25965141c7145) (l 9 0xd2eee9ea7b0a8a25965141c7145)))) (n 28 (l 9 0xd12a6f2acb97d94ec89e7659145) (n 18 (l 9 0xeec2afea7207662b97d94c30145) (n 25 (l 9 0xd2eb0abe95d6d94ec8c309e7145) (n 46 (l 9 0xee9ea78a2d94b0a207c30596145) (n 54 (l 9 0xefba6fb0a5d6207d34c309e7145) (n 59 (l 9 0xea75d6bcad34c308a25141c7145) (l 10 0xb0abe9ea75d6207d34c308a2514145)))))))))))) (n 4 (n 0 (n 22 (l 7 0xbeeb239deec31d9820451) (l 9 0xefbb239de0c7642e2fbaa720491)) (n 28 (l 9 0xb239deec3ceab97642bf8452514) (n 3 (n 22 (l 8 0xeba9de899bee8ec820514451) (l 9 0xe2fbaaea77a26428ec491820514)) (n 22 (n 25 (l 8 0xefbb239dec30465baf820514) (n 30 (l 8 0xcefba5470b23eba8205141c7) (l 9 0xcefba5470eecea78e28205141c7))) (n 25 (l 9 0xefbb239dee2fc2aba55e0452514) (n 17 (n 39 (l 8 0xcf3aaebf8eec8a28205141c7) (n 42 (l 8 0xefbb2389ee2f8205141c7082) (n 47 (l 8 0xefbb2389eeba8205141c7082) (n 30 (l 8 0xeb8b23cf3bae8205141c7082) (l 9 0xeb8eec8e2cf3bae8205141c7082))))) (n 39 (n 46 (l 8 0xe30eeccf38a28205144921c7) (n 42 (l 8 0xe2feec8179658a25144921c7) (l 9 0xcefe30eec8179658a25144921c7))) (n 42 (n 30 (l 8 0xe2fb238179655144921c7082) (l 9 0xe2feec8e28179655144921c7082)) (n 46 (n 30 (l 8 0xeb8b23c02cf38205144921c7) (l 9 0xeb8eec8e2c02cf38205144921c7)) (n 56 (n 30 (l 8 0xb23817cf39655144921c7082) (l 9 0xeec8e2817cf39655144921c7082)) (n 30 (l 9 0xcefb23817c02eba9655144921c7) (l 10 0xcefeec8e2817c02eba9655144921c7)))))))))))) (n 28 (n 51 (l 9 0xefbb23a5244d78a5ee9c2d94e38) (n 59 (l 9 0xdb64575004b4baa9e3099bcae05) (n 17 (l 9 0xb239de2afa6abb4099e055000c3) (n 47 (n 2 (l 7 0xb23d125005c3aaa79e145) (n 0 (l 8 0xb239ded12d83aaa659208145) (l 9 0xb239de5c3d94d12aaa659208145))) (n 2 (l 9 0xd34baaa528ec29ee055005c334d) (n 23 (n 35 (l 8 0xd94d1278a208e05aaa65934d) (l 9 0xd12a6ab0a7a7d94208e0565934d)) (n 35 (l 9 0xbaad1278a208e05d8350065934d) (n 52 (l 9 0xaa9b0a7a7d8350065934d208145) (l 10 0xbaab0a7a7a52208e05d8350065934d))))))))) (n 51 (n 17 (n 30 (l 8 0xeb8b23a60582bae6db5141c7) (n 35 (l 8 0xeb8edb582bae82051428a1c7) (n 59 (n 2 (l 7 0xeb8bae8a282051428a1c7) (l 8 0xea7e16bae8a282051428a1c7)) (n 2 (l 8 0xeb8a60b0abae8a26db5141c7) (l 9 0xea7a60e16b0abae8a26db5141c7))))) (n 22 (n 30 (l 8 0xba5b23a60ebad94c306db1c7) (l 9 0xea7ba58e2a60edbd94b0ac301c7)) (n 41 (n 54 (l 7 0xe30b0a7a7bae5db34d1c7) (n 30 (l 8 0xeb8bae5dbc02b2c51434d1c7) (n 2 (l 8 0xeb8bae5dbb0a8a251434d1c7) (l 9 0xe30ea7bae5dbb0a8a251434d1c7)))) (n 30 (l 9 0xeb8ba5b235e0c02d946d234d1c7) (n 54 (l 8 0xe30ba59e35e06d2ecdb0a1c7) (n 23 (n 35 (l 8 0xeb8ecdc0296551449228a1c7) (n 2 (l 8 0xeb8ecdb0a9658a25144921c7) (l 9 0xe30ea7ecdb0a9658a25144921c7))) (n 35 (l 9 0xeb8ba56d2ecdc0282051428a1c7) (n 59 (n 2 (l 8 0xeb8ba58a282051449228a1c7) (l 9 0xe30ea7ba58a282051449228a1c7)) (n 2 (l 9 0xeb8ba56d2b0a8a282051434d1c7) (l 10 0xe30ea7ba56d2b0a8a282051434d1c7)))))))))) (n 17 (n 41 (n 25 (l 8 0xd2eb0a7a7596e055006db0c3) (l 9 0xd2eea7b0a7a2096014e051c36db)) (n 56 (l 9 0x9e389eb0a642baa1c3edb014820) (n 25 (n 59 (l 7 0x9e3baed20a96bca500145) (n 10 (l 8 0x9e3baed20a965006db1450c3) (l 9 0xb23baed209debdba965001450c3))) (n 30 (l 9 0xebaaaeb23d20bdb0141c3582145) (n 0 (l 9 0xefb6efb0abaa8e7582d200c7145) (n 35 (l 9 0xebaaaed20edbbca0c7582514145) (n 42 (l 9 0xefb6efb0ad200c79c28a2514145) (l 10 0xedbb0abeeea7d200960c78a2514145)))))))) (n 41 (n 2 (l 9 0xd2eb0a7a25dbeba0140c7e0534d) (n 56 (l 9 0xdb68991c3500b0a7a7bae5db34d) (n 0 (l 9 0xd2eb0a7a758dd836591c86db145) (n 3 (n 30 (l 8 0xd2ee9958db2c6db514208145) (l 9 0xd2eea766258db0a6db514208145)) (n 23 (n 25 (l 8 0xb0a7a7d94d34c3034d208145) (l 9 0xea7b0a7a2d94207d34c3034d145)) (n 25 (l 9 0xd2eb0a7a7d9458dc306db208145) (l 10 0xd2eea7b0a7a2d9458d207c306db145))))))) (n 56 (n 3 (l 9 0x9e389eb0a642baa0146d282034d) (n 34 (l 9 0xaaaba55e06d2ecdb0a9c25141c7) (l 10 0xb2329e9c2d94025baa5e06d2ecd647))) (n 0 (n 59 (l 8 0xbaad829e3592d20bca647145) (n 2 (l 8 0xbaab23d2029e49bbcd1c3145) (n 47 (l 9 0xb23aaa592d209ded836591c8145) (n 7 (l 9 0xb2c8e778abaad2049b58ddb6145) (n 18 (n 10 (l 8 0xbaa9e3d8382065934d208145) (l 9 0xbaab239ded8382065934d208145)) (n 10 (l 9 0xbaa9e3d2058dd836db659208145) (l 10 0xbaab23d209de58dd836db659208145))))))) (n 2 (n 46 (n 59 (l 8 0x8e2eba82051449228a1c7145) (n 10 (l 8 0x8e26d21c3eba82051434d145) (l 9 0xb2389e6d21c3eba82051434d145))) (n 59 (l 9 0xeaa8e2817d12bca9655141c7145) (n 3 (l 9 0xb2c8e278aeaad2049bbcd514145) (n 10 (n 18 (l 8 0xeaa8e281796551434d1c7145) (l 9 0xeaa8e2d205db96551434d1c7145)) (n 27 (l 9 0xeaab23d2089e96551434d1c7145) (l 10 0xeaab2389e817d12bcd9655141c7145)))))) (n 3 (n 47 (l 9 0xb239de899eaa592d20514208145) (n 18 (n 30 (l 8 0xbaab23e9982051434d208145) (n 35 (l 8 0xbaae9982051434d28a208145) (l 9 0xbaaea7662b0a82051434d208145))) (n 30 (l 9 0xbaab23d20e9958d6db514208145) (n 35 (l 9 0xbaad20e9958d6db51428a208145) (l 10 0xbaaea7662d2058db0a6db514208145))))) (n 46 (n 59 (l 9 0xea78e2d94592647c3082028a145) (n 34 (l 9 0xea76d258db0a207c30820514145) (n 39 (l 9 0xd946d258db0a6591c8c30820145) (l 10 0xb2329ee99d946d258d1c8c30820145)))) (n 59 (n 58 (n 18 (l 8 0x8e2817bcac309655141c7145) (l 9 0x8e2d205d6bcac309655141c7145)) (n 22 (l 9 0x9e78e2d20d94bca647c30965145) (l 10 0xc2a9e78e2817d94d12bca647965145))) (n 22 (n 34 (l 9 0xea7d20b0abdb207c30965514145) (n 10 (l 9 0x9e3d20e99d941c8c309656db145) (l 10 0xb23d209debdbe99d941c8c30965145))) (n 34 (n 27 (l 9 0xc2aea7d20b0a20796551434d145) (l 10 0xc2aea7817d12b0abcd207965514145)) (n 58 (n 10 (n 18 (l 8 0x817207c309658e351434d145) (l 9 0xd205db207c309658e351434d145)) (n 27 (l 9 0xb23d20207c3096579e51434d145) (l 10 0xb23817d12bcd207c3096579e514145))) (n 10 (n 7 (l 9 0xd348176d2c2a9e3d9496534d145) (n 18 (l 9 0xc2a9e3817d9496565934d208145) (l 10 0xc2a9e3d205dbd9496565934d208145))) (n 27 (l 10 0xc2ab23d209ded946591c896534d145) (l 11 0xc2ab239de817d94d12bcd6591c8965145))))))))))))))))))))

private theorem c88 : P 962036112771411389 12 := chk_P d88 962036112771411389 12 (by decide +kernel)

private def d90 : Cert :=
  n 11 (n 36 (n 3 (l 8 0xbe9cac9e1716388df7659000) (n 14 (l 8 0xbe9cac9e1716699df7db6000) (n 22 (l 8 0xbe9cac9e1c00df7db6659208) (l 9 0xbe9cac9e1c1c699017df7db6208)))) (n 41 (n 23 (l 8 0x9dec1c69984ddf7db6b2c208) (n 26 (l 8 0x9e784d38871cc00df7db6b2c) (n 48 (l 8 0x9de85b356df7db6b2c659208) (n 13 (l 8 0x9de71bd83df7b2c659208000) (l 9 0x9de85b716388d83df7b2c659000))))) (n 3 (n 13 (l 8 0xde3b2d9de71baaa659208000) (n 27 (l 7 0xde3b2d5aa9de388659000) (n 39 (l 8 0xcacaaa59c388df7bef659000) (l 9 0xde3b2daa1c9e59c388bef659000)))) (n 22 (n 39 (l 8 0xbdbcacc30025388df7db6659) (l 9 0xc009616efde3b28c9e388db6659)) (n 27 (l 9 0xdadc2ade3b280259de34d388659) (n 14 (n 39 (l 8 0xcac699df7db6befaaa71c000) (l 9 0xdadde3b28aa1c9e699bef71c000)) (n 39 (l 9 0xbcdcacc2a725699017df7db6208) (n 44 (n 0 (l 8 0xbcd86a79e699df7db671c208) (n 33 (l 8 0xc1c79e699df7db6bef5d7208) (l 9 0xc2a72579e699bcddf7db65d7208))) (n 48 (l 9 0xbcd865de3c9e699db6a285d7208) (l 10 0xdadbcd86ade3c9e95c699017a28208)))))))))) (n 3 (n 13 (n 58 (l 8 0xb2cb698e278a2026db514145) (n 34 (l 8 0xaa9b67b0a088df76db514145) (n 35 (l 8 0x71b78a659088500b6daaa145) (n 2 (l 7 0xb6ca6a29e71b500df7145) (n 45 (l 8 0x71b78a500df7aaa659208145) (l 9 0xaa9b0a7a771b500df7659208145)))))) (n 58 (n 36 (l 8 0xcb2a6fb0a862448596514145) (n 50 (l 7 0xbef2a18a3b56448514145) (l 9 0xb6ca63bca89e85b582211514145))) (n 2 (n 10 (l 8 0xb6da6adf78e271b014451145) (l 9 0xde3b2da6faa16dc89e014385451)) (n 34 (n 45 (l 7 0xc9bbca448514385df7aaa) (n 14 (l 7 0xbe9cac6e4a96df79e7451) (n 27 (l 8 0xa69a96b0a448df79e7514145) (n 41 (l 8 0xb0a448df79e7924596514145) (l 9 0xcac2af924a96448df79e7514145))))) (n 10 (n 35 (l 8 0xcb26dcb6d5aa448500659145) (n 45 (l 8 0xcb26dc448500df7aaa659145) (n 27 (l 8 0xa69a96448500df79e7659145) (l 9 0xca9aa459c448500df79e7659145)))) (n 27 (l 9 0xa69a96b6c8f79de448385500659) (n 35 (l 9 0xaa1c9eb6d59c448385500bef659) (n 45 (l 9 0xaa1c9e448385500df7bef71c659) (n 42 (l 9 0xcac7a7448385500df7bef71c659) (l 10 0xbe9cac7a49e1716448385500df7659)))))))))) (n 13 (n 34 (n 45 (l 8 0xdf7eaa6d769420296528a145) (l 9 0xc2a0a7eb7207a656d7694b0a145)) (n 58 (n 26 (l 8 0xc30b47202a28a65b0a5d7145) (l 9 0xc30b47202b23a6529e6d7a14145)) (n 45 (n 26 (l 8 0x95c017202df7aaaa2828a145) (n 0 (l 8 0xde371b78a659088aaaa28145) (l 9 0xde395c6d7a1478a659088aaa145))) (n 2 (l 9 0xb23a1469b72501778adc7a6a145) (n 26 (n 0 (l 8 0xaa9a27b0adf771c1c8db6145) (n 7 (l 7 0xc2aa27a65b0adb65d7145) (n 40 (l 8 0xc2a725df7db65d728a208145) (n 28 (l 8 0xaa9b0adf7db69e75d7208145) (l 9 0xc2aa65b0adf7db69e75d7208145))))) (n 0 (n 7 (l 7 0xb289e378aa6adb66db145) (n 35 (l 8 0x71b78adb6aaaa28659208145) (n 40 (l 8 0x71b78adf7db6aaa659208145) (l 9 0xaa9b0a7a771bdf7db6659208145)))) (n 7 (l 8 0xb289e378a536c2aa656d7145) (n 35 (l 9 0xc2adb65287256d778a659208145) (n 40 (l 9 0xc2a7256d778adf7db6659208145) (n 28 (l 9 0xaa9b0a7a7d94df76595d7208145) (l 10 0xc2ab0a7a7a656d7d94df7659208145))))))))))) (n 2 (n 41 (n 14 (l 8 0xdf71dc6e179e691880b2c30c) (n 0 (l 8 0xdf71dc6e1b2c29e69130c145) (l 9 0xeb77076e189e2ac5d169430c145))) (n 14 (l 9 0xef779a468b2d1dc6ef86a8cc880) (n 27 (l 9 0xa2250095178ab2d1f7eaa8cc145) (n 34 (n 17 (l 8 0xdf7eecb472afeaa51430c145) (n 44 (l 8 0xeaa694dc7bef9655d730c145) (l 9 0xef71edeaa694bca9655d730c145))) (n 44 (n 0 (l 8 0xaa1df71dc79e691bef30c145) (n 17 (l 8 0xeb7707aa1bef79e51430c145) (n 28 (l 8 0xaa179e694df7bef5d730c145) (l 9 0xeaa86579e694dc7bef5d730c145)))) (n 0 (l 9 0xef7bca86a79a468b6d1dc8cc145) (n 17 (l 9 0xdf7ede2af86ae9c1ed8cc514145) (n 55 (l 9 0xbca86a79a52895cb6d5d730c145) (n 10 (l 9 0xeaab47725a2851a8ccefb5d7145) (n 26 (n 28 (l 8 0xaa1efbbefb6da285d730c145) (l 9 0xeaa865b47efbbefa285d730c145)) (l 10 0xebaaa195c1ededea148ccbef5d7145))))))))))) (n 14 (n 34 (l 9 0xdf7eecc87a6f6e4a96b6769130c) (n 27 (l 9 0xb6ca68a96d919dedf71d98cc000) (n 35 (l 9 0xefb7b2dad468aa159c1d9bef000) (n 45 (l 9 0xef77b2aa1a11699bef71c30c000) (n 30 (l 9 0xbe9d91a2caa159cdf71d930c000) (n 40 (l 9 0xef77166991f2aa1db6bef30c000) (n 7 (l 8 0xbe9eec9e1d91696aa430c000) (l 10 0xef7b32a6f9e1aa459cd9169930c000)))))))) (n 27 (n 45 (l 9 0xa2846550020c8f7899eaa78a145) (n 34 (l 9 0xc11969ea7a96dc720cb0a514145) (n 58 (l 9 0xc11969b2c29ea148cc207596145) (n 17 (l 9 0xb0a7a7df71d9a69a968cc500145) (n 35 (l 9 0xdb6528c30025a9678a6591c8145) (n 40 (l 9 0xc30025df71d9a9620c78adb6145) (l 10 0xd94030969b0a7a7df71d9a9620c145))))))) (n 34 (n 45 (l 9 0xef7eaa96545769420cbcacb2145) (n 17 (n 41 (l 8 0xea7b0adc792459651430c145) (n 42 (l 8 0xdf7eecc872af9e751430c145) (n 44 (l 8 0xea7dc7bef92459651430c145) (l 9 0xef71f2ea7bca92459651430c145)))) (n 41 (l 9 0xea75d6694dc720cb0ac30924145) (n 42 (n 7 (l 8 0xeec2af6949e79655d730c145) (l 9 0xef7b322af69420c9e79655d7145)) (n 7 (l 9 0xeec2afea79645d6694c3030c145) (l 10 0xef7b322afea79645d669420cc30145)))))) (n 41 (n 58 (l 9 0x91eb2c2a1c115d669430c207145) (n 17 (l 9 0xb0a8677a4df71d971650030c145) (n 7 (l 9 0xdb651a597030b0a8677a430c145) (n 26 (l 9 0xb0a867c1c017308df7db6924145) (n 0 (l 9 0xb0a8677a4716308df7db6659145) (l 10 0xb0a8677a4c1c597d94308df7659145)))))) (n 17 (n 58 (l 9 0xeec7a4bef2a1c87b568cc514145) (n 7 (l 8 0xeec2af8677a4a968cc500145) (n 30 (l 9 0xb6caa159cdf78cc500bef659145) (n 35 (l 9 0xbca86ab6d59c500efbcb2659145) (n 44 (l 9 0x9e1aa459c500df7bef65930c145) (n 22 (l 9 0xef7bca867500cb292465930c145) (n 33 (l 9 0xef7b64500cb2bef71c65930c145) (l 10 0xef7aa4b67bca500cb271c65930c145)))))))) (n 45 (n 58 (l 9 0xefb20c8da7b22af5288655d7145) (n 26 (l 9 0xef7bca86a95c01720ccb2a28145) (n 0 (n 10 (n 8 (l 7 0xde3cb2aaaa2871c659145) (l 8 0xef78cccb2aaaa2871c659145)) (n 59 (l 8 0xaa18cccb2befa2871c659145) (l 9 0xde3aa1c9e308befa2871c659145))) (n 10 (n 8 (l 8 0xde395ca14cb2aaa6595d7145) (l 9 0xef795ca148cccb2aaa6595d7145)) (n 59 (l 9 0xaa195ca148cccb2bef6595d7145) (l 10 0xde3aa1c9e95ca14308bef6595d7145)))))) (n 58 (n 30 (l 9 0x9615d6b2ca148cc207c30bef145) (n 44 (l 9 0x9249615d669430c207c30bef145) (l 10 0xa2451a8cc23b1f29612af597c30145))) (n 30 (n 0 (l 9 0xde3b28aa159c3081d9db6bef145) (n 7 (l 8 0xd94a2cc2a8655978ccbef145) (n 22 (l 9 0xde3b28536961308c30bef659145) (n 35 (n 20 (l 8 0xc30aa195cbef6595d7208145) (n 28 (l 8 0xaa1db6befa286595d7208145) (l 9 0xc2a865db6befa286595d7208145))) (n 20 (n 28 (l 8 0xaa1308df7befb2c6595d7145) (l 9 0xc2a865308df7befb2c6595d7145)) (n 28 (l 9 0xb28aa1308df7db6bef6595d7145) (l 10 0xc2ab28865308df7db6bef6595d7145))))))) (n 35 (n 0 (l 9 0xbca86a59cec8cb21d9db6a28145) (n 7 (l 8 0xc2adb6528bca865597efb145) (n 22 (l 9 0xdb6528bca865ec8cb2c30659145) (n 33 (l 9 0xdb6528c1cec8cb2bef6595d7145) (l 10 0xc2adb6528725bcaec8cb26595d7145))))) (n 7 (n 0 (l 9 0xaaa9289e1b3b2af59adb630c145) (n 33 (l 9 0xeeca24db651a597c30bef30c145) (l 10 0xeec2afc2aa27925db651a59730c145))) (n 0 (n 44 (l 9 0x9e1aa459c699308df7db6bef145) (n 22 (l 9 0xef7bca867a2420cdb6cb2659145) (n 33 (l 9 0xef7a2469920cdb6cb2bef71c145) (l 10 0xef7aa4a2769920cbcadb6cb271c145)))) (n 22 (n 40 (l 9 0xef7bca86520cdb6cb2c30659145) (l 10 0xef7b322af867964d9420cc30659145)) (n 33 (l 10 0xef7b32d94a24c1c69920cbef5d7145) (n 40 (l 10 0xef7c2a72569920cbcadb6cb25d7145) (n 44 (n 20 (n 28 (l 8 0xaa4308df7bef9e76595d7145) (l 9 0xc2a925308df7bef9e76595d7145)) (n 28 (l 9 0xaa4699308df7db6bef9e75d7145) (l 10 0xc2a925699308df7db6bef9e75d7145))) (n 8 (n 20 (n 28 (l 8 0xaa4bcadf7cb29e76595d7145) (l 9 0xc2a925bcadf7cb29e76595d7145)) (n 28 (l 9 0xaa4699bcadf7db6cb29e75d7145) (l 10 0xc2a925699bcadf7db6cb29e75d7145))) (n 20 (n 28 (l 9 0xef7aa4bcacb29e76595d730c145) (l 10 0xef7c2a925bcacb29e76595d730c145)) (n 28 (l 10 0xef7aa4699bcadb6cb29e75d730c145) (l 11 0xef7c2a925699bcadb6cb29e75d730c145))))))))))))))))))))))

private theorem c90 : P 920343727129656749 12 := chk_P d90 920343727129656749 12 (by decide +kernel)

private def d92 : Cert :=
  n 14 (n 35 (l 9 0xd91a2eaab11bbf8582860edecc0) (n 33 (l 9 0xeecaefa6891e691582d84b8ccc0) (n 36 (l 9 0xcefeec022ae7a44d91696b8c75d) (n 26 (n 41 (l 7 0xda20330a7aece3875d30c) (l 9 0xaeacc08a8b3bbf89c2d8475d30c)) (n 40 (l 8 0xe2faea582d846fb79d80ccc0) (n 47 (l 8 0xeeca960a779d80c451d84880) (n 42 (l 8 0xeec79d6c49c2d9180c880e38) (l 10 0xeece160a7ae20336c4a6032e79dd91)))))))) (n 33 (n 17 (n 35 (l 7 0xeba03352bbeeede144582) (n 47 (l 8 0xeec7a4096eba0141443cf30c) (l 9 0xcc5129eecad403a7a4096b8c3cf))) (n 35 (l 9 0xeb6500cefad7ba8144c02ede592) (n 0 (n 41 (l 7 0x91e6960b6b2bb8c3cf145) (l 9 0xbebba8b3b91e69648c0b61053cf)) (n 40 (l 9 0xede6965ebbf3144dba0b048c3cf) (n 2 (n 41 (l 8 0x79e694b2cad7b8ccc5eba3cf) (l 9 0xb97aecede694bf3312144eba3cf)) (n 26 (n 41 (l 8 0xeb6b2cad7cc5c309243cf30c) (l 9 0xeb6105cefeecad748cc309243cf)) (n 41 (l 9 0xebad94aec91e5d6b8ccc5c303cf) (n 43 (l 9 0xebad84173efb7a4b8c496c303cf) (n 46 (l 9 0xeec7a4cf3144ebad94592c303cf) (l 10 0xcefeec7a45d6144ebad9448cc303cf)))))))))) (n 36 (n 0 (n 4 (l 8 0x59669148cbafeecae775d3cf) (n 18 (l 8 0xeec2afae7b9adb675d3cf145) (n 47 (l 8 0xeecd916969e775d3cf30c145) (l 9 0xee9ae7d91696b8cb0a75d3cf145)))) (n 43 (n 4 (n 17 (l 7 0xb8cefbebacf375d5963cf) (n 12 (l 7 0x696efbebacf3c3075d3cf) (l 8 0xb9a592efbebacf3c3075d3cf))) (n 17 (l 8 0xee9b8ccc5eba75d5963cf28a) (n 18 (l 8 0xeb6b9acc5efbc3075d3cf28a) (l 9 0xeb6ee9696b8ccc5c3075d3cf28a)))) (n 17 (n 47 (l 8 0xeecea77541448a25963cf30c) (n 4 (l 8 0xeecea7754b8ccf38a25963cf) (l 9 0xee9ea7754b8cb0acc58a25963cf))) (n 4 (n 46 (l 8 0xeecea7754592cf3c308a23cf) (n 22 (l 8 0xcefeecea7754c308a23cf30c) (l 9 0xcefeecea769475748cc308a23cf))) (n 46 (l 9 0xee9ea7da251d496b0acc5c303cf) (n 18 (l 9 0xeec2afea7da251a757cc5c303cf) (n 20 (n 47 (l 8 0xeecea75d6c308a23cf30c145) (l 9 0xee9ea75d6b0acc5c308a23cf30c)) (n 47 (l 9 0xeecea7da275759ac303cf30c145) (l 10 0xee9ea7da275759ab0acc5c303cf30c))))))))) (n 41 (n 23 (l 9 0xeb6e300a789e6941732ac34c3cf) (n 26 (n 0 (l 7 0xd829eb34cb0ae0575d3cf) (l 9 0xeb6e300a7ae217334cb0a75d3cf)) (n 0 (n 2 (l 8 0xaebb0a79db8c351e056db3cf) (l 9 0xae7b0a79dd91b8c356e056db3cf)) (n 54 (l 9 0xcc5e3058d32eae7b0a79d6db3cf) (n 30 (n 56 (l 8 0xb2cad4b8c351cf36db3cf082) (n 13 (l 8 0xb2cad4cc5c02ebabae6db3cf) (l 9 0xb2cad4582c11b8ccc5eba6db3cf))) (n 43 (n 56 (l 8 0xb8c351cf375d6db3cf28a082) (n 13 (l 8 0xcc5c02ebabae75d6db3cf28a) (l 9 0x582c11b8ccc5eba75d6db3cf28a))) (n 56 (l 9 0x754b8c351b0a9c2cf38a26db3cf) (n 2 (l 9 0x754b8c351b0acc5eba8a26db3cf) (l 10 0xea7c11b8c356754b0acc58a26db3cf))))))))) (n 17 (n 35 (n 47 (l 6 0xeaaede014144582820) (l 9 0xedb78a105e3acc052baae582820)) (n 43 (n 4 (l 8 0xeb8033bae320efb79d5823cf) (n 30 (l 8 0xebae05cc0bae3205826db3cf) (n 56 (l 8 0xbae320edbcc075d3cf28a082) (l 9 0xbae320edbe80cc558275d3cf28a)))) (n 30 (n 42 (l 8 0xe38bdb14480c500b2c3cf082) (l 9 0xeb817311bbee320014582b2c3cf)) (n 47 (l 9 0xaaaea7582eec02251d80c1443cf) (n 0 (l 9 0xedbb0a105e16aae0a732075d3cf) (n 42 (l 9 0xb2cedb28417875480c9c28a23cf) (n 4 (n 2 (l 8 0xeb8eecbae320754cf38a23cf) (l 9 0xeecea7bae320e16754cf38a23cf)) (n 56 (l 9 0xbae320edb754b0a9c2cf38a23cf) (l 10 0xea7bae320edb096754b0acc58a23cf))))))))) (n 43 (n 26 (n 4 (l 8 0xeb803348cc02efba2875d3cf) (n 0 (l 8 0xecd312e05d82a2875d3cf28a) (n 56 (l 8 0xecd312d82cf3a2875d3cf28a) (l 9 0xeb60b0ecd312cc5a2875d3cf28a)))) (n 4 (l 9 0xeb8033ba8c02592320efb79d8cf) (n 12 (n 56 (l 7 0xedb75d78ad82cc0a283cf) (l 9 0xeb6030edb09675d78acc5a283cf)) (n 22 (l 9 0xeb6030ba8edb75d8cf78acc5820) (n 0 (l 9 0xba86d275d8cfecd78ae05d82820) (n 30 (l 9 0xe38eb6c02173ba86d28cf82034d) (n 56 (l 9 0xba86d275d8cfecdd82cf382028a) (l 10 0xeb60b0ba86d275d8cfecdcc582028a)))))))) (n 0 (n 22 (l 9 0xedbb0abeea2732079d8cfdb6105) (n 35 (l 9 0xbcdede284e05aaaba86d2d82820) (n 4 (l 9 0xe2fefbb28baa6a079d3129c23cf) (n 30 (l 8 0xb28baa6d2bcd320e05d823cf) (n 46 (l 9 0xdb60a76d2ecdb0ae0582075d3cf) (n 27 (l 9 0xd829e882030db0ae05aaa75d3cf) (n 12 (l 9 0xeeca270b62afe05aaa75d69a3cf) (n 44 (l 9 0xdb60a781abcde05aaa75d4923cf) (l 10 0xd829e881aecdbcae05aaa75d4923cf))))))))) (n 22 (n 35 (l 9 0xbdbede284cc5dba528ba5c30820) (n 30 (n 46 (l 8 0xcc511bebad94c30b2c8203cf) (n 4 (l 8 0xcefb2ca1480cebac309653cf) (l 9 0xebad94a2cbdb80ccc5c309653cf))) (n 40 (n 4 (l 8 0xcef80cefbebac3096575d3cf) (l 9 0xeb6edb80cbcacc5c3096575d3cf)) (n 4 (l 9 0xcefeecea7ba5320754c308a23cf) (n 47 (l 9 0xeecea7da251d80cc309653cf145) (l 10 0xea7ba5da232051dedbb0acc5c303cf)))))) (n 35 (n 47 (l 9 0xdb6eaac02528ede817105965492) (n 4 (l 8 0xeb8ab3ba55e0edea14c02492) (l 10 0xeb8c2acc5d82528ba55e06d2ecd78a))) (n 46 (n 4 (n 30 (l 8 0xeb8c02cf3b2c8205144923cf) (n 2 (l 8 0xeb8eec754cf38a28204923cf) (l 9 0xe30eecea7754cf38a28204923cf))) (n 30 (l 9 0xeb8173c02d946d2b2c8203cf34d) (n 54 (l 9 0xcc5e306d2ecdb0a9e782075d3cf) (n 56 (l 9 0x7546d2ecdb0a9c2cf38a28203cf) (l 10 0xea70b07546d2ecdb0acc58a28203cf))))) (n 27 (n 30 (n 42 (l 8 0xb2ca1482030de05d829653cf) (l 9 0xeb8173c02d94a2c82030d9653cf)) (n 40 (n 42 (l 8 0x82030de05d8296575d3cf28a) (n 56 (l 8 0x82030dd82cf396575d3cf28a) (l 9 0xeb60b082030dcc596575d3cf28a))) (n 54 (n 5 (l 8 0xc2a82030db0a9e796575d3cf) (l 9 0xe30ab382030db0a9e796575d3cf)) (n 42 (l 9 0x75482030db0ae059c29658a23cf) (n 56 (l 9 0x75482030db0a9c2cf39658a23cf) (l 10 0xea70b075482030db0acc59658a23cf)))))) (n 30 (n 54 (l 9 0xe38c2acc5b28817bcd3129653cf) (n 56 (l 9 0xcea817b2ca143123449653cf082) (n 12 (l 9 0xeaacefb2ca14144c029655d73cf) (n 42 (l 9 0x817b2ca14bcd1059654923cf082) (n 4 (l 9 0xcef817b2ca14c02eba9654923cf) (l 10 0x817b2ca14bcdcc5c02eba9654923cf)))))) (n 54 (n 47 (l 9 0xeecc2aa2775781a3129653cf145) (n 12 (n 44 (l 8 0xe38c2acc57579e796569a3cf) (n 5 (l 8 0xc2aa27757efb96569a3cf28a) (l 9 0xe30ab3a27757efb96569a3cf28a))) (n 44 (n 5 (l 8 0xc2a75781a9e79654923cf34d) (l 9 0xe30ab375781a9e79654923cf34d)) (n 5 (l 9 0xc2aa2775781aecd9654923cf28a) (l 10 0xe30ab3a2775781aecd9654923cf28a))))) (n 13 (n 40 (n 42 (l 8 0x75781ae059654923cf28a082) (l 9 0xeb817375781ac029654923cf28a)) (n 42 (n 20 (l 8 0x817b0ae059c29658a24923cf) (l 9 0x75781ab0ae059c29658a24923cf)) (n 56 (n 20 (l 8 0x817b0a9c2cf39658a24923cf) (l 9 0x75781ab0a9c2cf39658a24923cf)) (n 2 (n 20 (l 8 0x817b0acc5eba9658a24923cf) (l 9 0x75781ab0acc5eba9658a24923cf)) (n 20 (l 9 0xea7817b0acc5c309658a24923cf) (l 10 0xea775781ab0acc5c309658a24923cf)))))) (n 40 (n 56 (l 9 0xcea75781a312284efb9653cf082) (n 32 (n 42 (l 8 0xbca105efb96575d4923cf082) (n 4 (l 8 0xcefc02efbeba96575d4923cf) (l 9 0xbcacc5c02efbeba96575d4923cf))) (n 42 (l 9 0x75748cbca105efb96569a3cf082) (n 4 (l 9 0xcef75748cc02efbeba96569a3cf) (l 10 0x75748cbcacc5c02efbeba96569a3cf))))) (n 56 (n 32 (l 9 0xeeccea7542849c29658a24923cf) (l 10 0xeeccea69475748c2849c29658a23cf)) (n 10 (n 32 (n 42 (l 8 0x7549c2efb9658a24923cf145) (l 9 0xea70b0754cc5efb9658a24923cf)) (n 42 (l 9 0x69475748c9c2efb9658a23cf145) (l 10 0xea70b069475748ccc5efb9658a23cf))) (n 32 (n 42 (l 9 0xeec7541449c2bef9658a24923cf) (l 10 0xea70b0cefeec7541449658a24923cf)) (n 42 (l 10 0xeec69475748c1449c2bef9658a23cf) (l 11 0xea70b0cefeec69475748c1449658a23cf)))))))))))))))))))

private theorem c92 : P 957542409050715189 12 := chk_P d92 957542409050715189 12 (by decide +kernel)

private def d94 : Cert :=
  n 34 (n 41 (n 26 (l 8 0xe79b359c2938df375d30c041) (n 2 (n 3 (l 7 0xdeed6ce3875d6db451041) (l 8 0xdf3d6cb8ce3875d6db451041)) (n 3 (l 8 0xdeee6cd6791be1675d451041) (l 9 0xdf3e6cd6791be16b8c75d451041)))) (n 46 (n 2 (l 8 0xd6c6c4cc3ec1e3882075d451) (l 9 0xe6cd67920e166c4cc3ec175d451)) (n 27 (n 22 (l 8 0xcf3de0303e6cd6775d451041) (n 51 (l 8 0xe79b359c280ce3875d451041) (n 39 (l 8 0xe6cde0303e38aaa75d451041) (l 9 0xb6cd6ade0303e42e3875d451041)))) (n 51 (l 9 0xe6cd670a4e1669180cec175d104) (n 2 (l 9 0xe2fb6cd6a820303691dc4ec175d) (n 44 (l 9 0xe2f5aa920303691dc49e775d041) (n 22 (l 9 0xe6fd67920dc4303ec1cb275d451) (l 10 0xe6fe32b67d6a920303691dc4ec175d)))))))) (n 26 (n 41 (n 2 (l 7 0xdf3035b2be2175c30c041) (n 33 (l 8 0xdf7cc0d76b2b30b92471c041) (l 9 0xe6cae7df7cc0d76e2475c30b041))) (n 44 (l 9 0x9e1aa40b6137e2f75c2cccc0041) (n 2 (n 51 (l 8 0xe2175cec1d75aeba2830c104) (n 33 (l 8 0xbebdc4ec1d40b6da2871c30c) (l 9 0xe2faea75cdc4ec1d40b6da2830c))) (n 51 (l 9 0xe79878928d759eb75c30bd84ec1) (n 33 (l 9 0xdc4dadbeb92830bec1d40cb271c) (n 53 (l 9 0xe32b6d92875c30bdc4ec1e79aeb) (n 36 (l 9 0xdf7136e6fae775c30bec1cb2000) (l 10 0xe6fe32dc4dadaea9e875c30bec1000)))))))) (n 36 (n 47 (n 59 (l 8 0x9e1759716451d84cb230c000) (n 29 (n 54 (l 7 0xcac30bdf79e7596041000) (l 8 0xcac44bdc43039e7596041000)) (n 54 (l 8 0xcac9e171630bdf7659041000) (l 9 0xcac9e171644bdc4303659041000)))) (n 59 (l 9 0xe61759d40cf29eb716b8c451d84) (n 51 (l 9 0xe6cae7d7644b32e12985d716041) (n 44 (n 4 (l 8 0x9e175971644bbae303041000) (n 12 (l 8 0x9e1759716d91df7a69041000) (l 9 0xdee9e175971644bd83a69041000))) (n 54 (l 9 0xdeee619ebca975971630b041000) (n 12 (l 9 0xdc4a72e619eb759716d40451041) (n 29 (n 4 (l 8 0xcaeae744bd40e795960c3041) (l 9 0xdeeca9ae744bd40e795960c3041)) (n 39 (n 4 (l 8 0xcae71644be796590c3041000) (l 9 0xdeeca971644be796590c3041000)) (n 4 (l 9 0xcaee6171644bd40aeb6590c3041) (l 10 0xdeeca9e6171644bd40aeb6590c3041)))))))))) (n 41 (n 2 (n 29 (n 51 (l 7 0xd75b2bb8ce386db451041) (l 8 0xdeeb2b303d40e386db451041)) (n 51 (l 8 0xd75b2be216dcb8c79e451041) (l 9 0xdeeb2be216dc303d4079e451041))) (n 33 (n 51 (l 7 0xdb544b32eb2b71679e041) (n 12 (l 8 0xb2b716d91d40df779e659041) (l 9 0xdeeb2b71644bd83d4079e659041))) (n 51 (l 9 0xe6cae7d7644b32e79de1671b041) (n 53 (l 9 0xdeee5ee1671b75944b303aeb041) (n 12 (n 28 (n 30 (l 7 0xb2bd91e38df7659041000) (l 8 0xe6cae7d91e38df7659041000)) (n 30 (l 8 0xb2be16d91df76db659041000) (l 9 0xe6cae7759e16d91df76db041000))) (n 28 (n 17 (n 30 (l 7 0xdeeb2be386590c3041000) (l 8 0xdeee6cae7e386590c3041000)) (n 30 (l 8 0xdeeb2bd83e386592cb041000) (l 9 0xdeee6cae7d83e386592cb041000))) (n 30 (l 9 0xdeeb2be1644bd836db659041000) (l 10 0xdeee6cae7759e1644bd836db041000)))))))) (n 39 (n 51 (l 9 0xe6cdb644bbae32011be1671dec1) (n 59 (l 9 0xe32baa59c80cbf9759451d84000) (n 46 (l 9 0xe6ce1672075944b6c4d83041000) (n 27 (n 12 (l 8 0xe6ce385aa759d91df7041000) (l 9 0xe6ce385aade075944bd83041000)) (n 12 (n 22 (l 7 0xcace6f759dc4d91041000) (n 4 (n 29 (l 7 0xe79bf8cacaaa451041000) (n 44 (l 7 0xe2faaa71c659451041000) (l 8 0xe6fe32aaa71c659451041000))) (n 29 (l 8 0xe79bf8cacd91df7aaa041000) (n 44 (l 8 0xe2fd91df7aaa71c659041000) (l 9 0xe6fe32d91df7aaa71c659041000))))) (n 22 (l 9 0xcace6f75944b820dc4d83041000) (n 54 (n 28 (n 44 (l 7 0xe2fdf7aaa6592cb041000) (l 8 0xe6fe32df7aaa6592cb041000)) (l 9 0xe79bf8cacde0759aaa2cb041000)) (n 28 (n 44 (l 8 0xe2f44bdc4aaa6590c3041000) (l 9 0xe6fe3244bdc4aaa6590c3041000)) (n 44 (l 9 0xe2f75944b820dc4aaa0c3041000) (l 10 0xe6fe3275944b820dc4aaa0c3041000)))))))))) (n 44 (n 51 (l 9 0xe388607160b644b6c432e75e041) (n 33 (n 2 (l 8 0xbeedc430379e71c451041000) (n 12 (l 8 0x716dc4d91bef79e659041000) (l 9 0xbee71644bdc4d8379e659041000))) (n 2 (n 46 (l 8 0x81c75e6c4e384510c3041000) (n 27 (l 8 0xde079d303e38aaa451041000) (l 9 0xe2f81c75edc4303aaa451041000))) (n 12 (l 9 0xe2fdc46dc5aa79e759d91041000) (n 28 (l 9 0xe2fbaa44bdc4d8379e659041000) (n 4 (n 22 (l 8 0xbee79e75944b8200c3041000) (l 9 0xe2fbaa79e75944b8200c3041000)) (l 10 0xe16aaede0bdb79e75944bd83041000))))))) (n 51 (n 33 (l 9 0xb8c8c1edea112c259cd75d84aeb) (n 2 (n 12 (l 8 0x79e75ca116c4ec1e38d75aeb) (n 27 (l 8 0x79dbaea118c1e38d75aeb820) (n 29 (l 8 0xbaea11ec1e38d75aeb820104) (l 9 0x8c1ede81cbaea11e38d75aeb104)))) (n 12 (l 8 0xe5e75c5b86c4db5468ec1aeb) (l 10 0xec18dd7b92d16c4db5a2ee16720aeb)))) (n 46 (n 2 (l 9 0xe2181c75e6c48c1ec3d40aeb451) (n 29 (l 9 0xe1644b6c4d83ec1d40e79aeb820) (n 59 (l 9 0xe16720879451d84d40aeb8e3659) (n 33 (l 9 0x71644b104d838c1d40aeb79e659) (l 10 0xe16720e5e44b6c4d838c1d40aeb659))))) (n 2 (n 27 (l 9 0xaeade079d303a118c1d40e38b6d) (n 29 (l 9 0xe2faea820303a11dc4ec1d40b6d) (n 32 (l 9 0xe2faea8c179eec3a11d40b6d104) (n 59 (l 9 0xe38bebaa1a118ccd40b6d71c104) (n 35 (n 42 (l 8 0xe2f451a03b6d79e71c104000) (l 9 0xbebe21451a03d40b6d79e71c104)) (n 42 (l 9 0xe2fa110ccdc4b6d79e71c041000) (l 10 0xbebe21a110ccdc4d40b6d79e71c041))))))) (n 27 (n 12 (l 9 0xe16b76aab468e5e759d40df7041) (l 10 0xe16b76aab0e8de0e5e75944b8c1d40)) (n 29 (n 54 (l 9 0xe79beba96e32de030bec1a28000) (l 10 0xe6fe32aea5ad44ba03320dc4ec1d40)) (n 54 (n 32 (l 9 0xe5ecb8beba968c1ecba28659000) (n 56 (l 9 0xef72cc8c17b9aeaa2871c659000) (n 59 (l 9 0xe79bebaa159c8cccb2a28659000) (n 35 (l 9 0xe79bebaa17b259ca286592cb000) (n 42 (l 9 0xc9ee6f30bdf7a2871c659041000) (l 10 0xbebc9ee6171630bdf7a28659041000)))))) (n 59 (n 22 (l 9 0xe79beb860323a11d40cb2659104) (n 33 (l 9 0xbeba118ccd40cb2b6d71c659104) (l 10 0xe6fe32aea8cc81ca11d40b6d659104))) (n 12 (n 22 (l 8 0xbebc9ee61a11dc4d40659041) (n 47 (l 9 0xaa1c9ea11dc4b6d71c659041000) (n 33 (l 9 0xc9ea11dc4d40b6daeb71c659041) (l 10 0xe5ecb8aeaa11dc4d40b6d71c659041)))) (n 22 (l 10 0xe797b2beb86044bdc4a038c1d40659) (n 33 (l 10 0xbebc9e44bdc4a038c1d40b6d71c659) (n 47 (l 10 0xc9e81c44bdc4a038c1b6daaa659000) (l 11 0xe5ecb8aea81c44bdc4a038c1d40b6d659)))))))))))))))))

private theorem c94 : P 859342689404065823 12 := chk_P d94 859342689404065823 12 (by decide +kernel)

private def d96 : Cert :=
  n 51 (n 11 (l 9 0xba892369e5ebb35d84a5259cc01) (n 35 (l 9 0xba852b5d1592c0273aeded75d84) (n 17 (l 9 0xd6ce9c58291ead4b8ca44ec13cf) (n 22 (l 9 0xede92852bb35a44dba070b8c3cf) (n 40 (l 9 0xe9c79aad748cec1c02d75d843cf) (n 54 (l 9 0xb2cad7a6948cb9a7a4ec1c1c3cf) (n 59 (n 46 (l 8 0xeba7300a4ad4d754923cf104) (l 9 0xeba7300a4694ad748cd753cf104)) (l 10 0xd6cb97ad469ee9c312a44902c013cf)))))))) (n 2 (n 35 (l 9 0xd6fad7014a03badedee9c452144) (n 46 (n 59 (l 6 0xd4052be9c4911443cf) (n 0 (l 8 0xb2b491a4414179e71c3cf0c3) (l 9 0xd6ce9cad4491a4414179e3cf0c3))) (n 41 (n 0 (l 8 0xb2b79e6910cc141df771c3cf) (l 9 0xd6cad45d169edf7e9c0cc1413cf)) (n 3 (n 53 (l 8 0xe9cad4491dc4b6d79e3cf041) (l 9 0xbebb2d500e9c491dc414179e3cf)) (n 44 (l 9 0x5005d169ee9c48cdc4141bef3cf) (n 0 (n 17 (l 8 0xbebdc4141edeb6d71c3cf30c) (n 55 (l 8 0xbeb79a141b6da2871c3cf30c) (l 9 0xbeb79a48cec1144b6da2871c3cf))) (n 17 (l 9 0xd6fdc4141edee9cad4b6d3cf30c) (n 55 (l 9 0xd6fa1469ead7141b6d71c3cf30c) (l 10 0xd6fa1469ee9cad748cec1144b6d3cf))))))))) (n 17 (n 35 (l 9 0xd75beb500badc9e59ce99144ec3) (n 59 (n 46 (l 7 0xd4052be997161449243cf) (n 0 (l 8 0xbebb6459c144cb26593cf30c) (l 9 0xd6fb6459ce99ad4144cb23cf30c))) (n 45 (n 58 (l 7 0xd6fc9ead43031041413cf) (n 5 (l 8 0xbebc9e303500df771c6593cf) (n 0 (l 8 0xbebc9edc430371c6593cf041) (l 9 0xd6fc9ead4dc430371c6593cf041)))) (n 46 (n 0 (l 8 0xb2b91e716a441416593cf0c3) (l 9 0xd6c91ee99716ad4a441413cf0c3)) (n 53 (l 9 0xdc4a727a4e99716ad43033cf041) (n 58 (l 9 0xcac7a4befad4a443031415963cf) (n 4 (l 9 0xcacaef7a47163035006593cf041) (n 43 (l 9 0xca97a4716303141df76593cf000) (l 10 0xbe9cac7a4716303141500df76593cf))))))))) (n 35 (n 54 (l 9 0xbebba8c9e5c0c1c592ec82c5659) (n 0 (n 46 (l 8 0x71c5922c510879eec3aeb659) (n 59 (l 8 0xbebb6d71c592144cb2a28659) (l 9 0xbebc9eb6d71c5922c5108a03659))) (n 46 (l 9 0xd7514b52b10879eec3c1ce99592) (n 3 (l 9 0xd6fad42c5c9e71ce99b6d592108) (n 11 (l 9 0xd6fc9eb6dc1cad7592204a28659) (l 10 0xc9eec8105d6fb6dc1ce99a14ad7592)))))) (n 46 (n 59 (l 9 0xdb6105d4052bc1ce995929243cf) (n 54 (l 9 0xb2b91ea5259c3cb141c00659208) (n 0 (l 9 0xb2b91ea5259c3cb1081416590c3) (l 10 0xd6c91ea5259ce99ad42cf108141c03)))) (n 59 (n 0 (l 9 0xdadbeb92859c69948c105cb23cf) (n 22 (n 54 (l 8 0xbeba24cb2c306593cf30c145) (l 9 0xd6fad4a24e99144cb2c303cf30c)) (n 54 (l 9 0xa24c1c699befad748ccb23cf145) (n 20 (l 9 0xd6fb64c1ce9948c144cb25d73cf) (l 10 0xd6fe9cc2d92865aad748c144cb23cf))))) (n 3 (n 41 (n 58 (l 7 0xd6c91ead41415963cf208) (n 5 (l 8 0xb2b91e716500df76593cf208) (n 20 (l 8 0xd6c91e716df76593cf208041) (l 9 0xb2b91e7163cbd40df7659208041)))) (n 58 (l 9 0xcb2b2d91ed6fad45922041413cf) (n 5 (n 22 (l 8 0xcacaef7a4500df76593cf208) (n 43 (l 8 0xc9e92ddd271c6593cf208000) (n 30 (l 8 0xb6cdd2500bef71c6593cf208) (l 9 0xcacb64dd2500bef71c6593cf208)))) (n 44 (l 9 0x91edd259c3cb108500bef659041) (n 20 (l 9 0xd6fc9e92ddd259c1086593cf041) (l 10 0xc9e92dbebdd259c3cb108d40659041)))))) (n 20 (n 41 (l 9 0xd6c91e141c1cdf7e995973083cf) (n 22 (l 9 0xdf7105070cacd6f7a4e9920c3cf) (n 4 (n 44 (l 8 0x91e71ce9948cc01bef5d73cf) (l 9 0xd6fc9e92d71ce9948cc015d73cf)) (n 44 (l 9 0x91ec1ce99dd2308045bef5d73cf) (l 10 0xd6fc9e92d141c1ce99dd23085d73cf))))) (n 41 (n 58 (l 8 0xc30045d6cad759a7a43083cf) (n 53 (l 8 0x91ead759c6993cb308c01df7) (n 11 (l 9 0xb2b91e7166995c0c01df7db6208) (n 22 (l 9 0xb2b91e308141c00df7db66593cf) (l 10 0xb2b91e5c0c1c699308045df7db63cf))))) (n 58 (n 44 (l 9 0x92479ac30045108312597bef3cf) (l 10 0xd6f141c2dad710831259a7b29283cf)) (n 22 (n 53 (l 8 0xc9e928dc420c2cfc01aeb659) (n 4 (l 9 0xcb2b2891eaef3cf2cc041c00659) (n 11 (n 44 (l 8 0x91e041c00df7db6bef659208) (l 9 0xbebc9e928041c00df7db6659208)) (n 44 (l 9 0x91e308141c00df7db6bef6593cf) (l 10 0xbebc9e928308141c00df7db66593cf))))) (n 44 (l 10 0xdd230813691e141c1c6990172cfbef) (n 4 (n 48 (l 7 0xd6fc9e928699ad748c2cf) (n 30 (n 0 (l 8 0xbeb48c2cfb6da2871c659041) (l 9 0xd6fad748c2cfb6da2871c659041)) (n 0 (l 9 0xbebb6d92869948c2cfcb271c041) (l 10 0xd6fb6d928699ad748c2cfcb271c041)))) (n 48 (l 10 0xc9e928699befad7dd2db6d452cf308) (n 53 (l 10 0xc9eb6d928699ad7dd23cb30871c041) (l 11 0xdadbebc9e928699dd23cb3081415c071c)))))))))))))))

private theorem c96 : P 931676779890252095 12 := chk_P d96 931676779890252095 12 (by decide +kernel)

private def d98 : Cert :=
  n 17 (n 47 (l 8 0xeaa6425ad720c9e014144ec3) (n 51 (l 9 0xedb10a7b9eb8582720ad4d75bae) (n 58 (l 9 0x79ec9b284bad582175ad4ec3820) (n 22 (l 9 0x78ae4511bcaed4052bec3820659) (n 50 (l 9 0xd75aab50017981c10aec3b6d659) (n 5 (l 8 0xbadaab82071b78aec3642500) (n 27 (n 42 (l 8 0xe7909978a500e38b6d8200c3) (l 9 0xbadd4052be7909978ae388200c3)) (l 10 0xd75aab500bade5e81c099284ec3e38)))))))) (n 47 (n 2 (l 9 0x81c9435c0a14eaaede144b6d492) (n 3 (l 9 0xc9e81caaae99014b6d5922c5108) (n 58 (l 8 0xc2dc9e817a14592ec8105965) (n 22 (l 9 0xec82c51367b2528c30025820659) (n 0 (n 4 (l 8 0xc9e81cecbb6daaaa28659492) (l 9 0xdadc9e81cec82c5aaaa28659492)) (n 4 (l 9 0xb6dc2ac9eecb528725817659492) (l 10 0xdadc2a528725c9e817ec82c5659492))))))) (n 2 (n 0 (l 9 0x79eecd2841780e8badaab81c6d2) (n 3 (l 9 0xe38eaad45bad720ad46d278a10d) (n 27 (l 9 0xeb8ab5173badae5a1478a82034d) (n 42 (l 9 0x79eecd28417895c817a14b6d492) (n 5 (l 8 0xae55e073a528badecd78a492) (n 46 (l 9 0x79eecd284eb8720ad4d75cf3492) (n 28 (l 9 0x79eecd284ceda14ad7e38d75492) (l 10 0x79eecd284eb8ceda14ae55e0d75492)))))))) (n 51 (n 28 (l 9 0xad7ba850becd2847b9db5e38492) (n 23 (l 9 0xedee7a2ca344db5e30528965492) (n 4 (n 11 (l 7 0xe30ae5ba8e5e592d75820) (l 9 0xbae96ba14edee7ae30592d75820)) (n 11 (l 8 0xdb5e30ae5ba8e5e6d258d820) (n 20 (l 9 0xefb6d258deb9e30ba578ad75820) (l 10 0xefb6d258deb9db5e30ae5ba878a820)))))) (n 58 (n 23 (l 9 0xefb37278a108175c2da14965492) (n 4 (l 9 0xc2da28ba50fbc9ead4592d75820) (n 59 (l 8 0xa14ae5bb2b70592d4582028a) (n 46 (l 8 0xad46d258d78ad45c03820208) (l 10 0xa14ae50f0b5649bc8d78ad45820208))))) (n 22 (n 3 (n 4 (l 7 0xe5ecaed40aeb50b820659) (n 5 (l 8 0xbaec9b78aaeb500820659208) (l 9 0xe5e28bd4052bbaec9b820659208))) (n 4 (l 9 0xecb528ae5bb27b9d75030820659) (n 20 (l 9 0xe79175ba5c9b78aec8c30820659) (n 30 (l 9 0xdb503096bba814b8206db659208) (l 10 0xe45d7603096bba8c9b2caec8820659))))) (n 3 (n 4 (l 9 0xe5ecb8badaab81cd4050b659492) (n 50 (n 5 (l 8 0xaea81c500b6d65949228a208) (n 20 (l 8 0xd6a81ce79b6d65949228a208) (l 9 0xaea81c2cad40e79b6d659492208))) (n 5 (l 9 0xbadaab81c6d278a50065934d208) (n 20 (l 9 0xd6abad81c6d2e7978ae0865934d) (l 10 0xbadaabe5e81c6d228be08d4065934d))))) (n 4 (n 46 (l 8 0xe30035e5eecb52b720659492) (n 0 (l 9 0xe5ecb8aea81cecbb6da28659492) (n 43 (l 9 0xe5ecb8c2d720ecbd75a28659492) (l 10 0xe5ecb8d6ac2decb528725817659492)))) (n 46 (n 59 (l 9 0xe79178c00d7652b72065949228a) (n 5 (l 9 0xc00db652b7206d278a65934d208) (l 10 0xdb5030e5e28b52b7206d2e0865934d))) (n 0 (n 59 (l 9 0xe45e32dadaea81ca2865949228a) (n 50 (l 9 0xdadaea81ce452caa28659492208) (n 5 (l 9 0xdadaea81c6d278aa2865934d208) (l 10 0xdadaeae5e81c6d228be08a2865934d)))) (n 27 (n 5 (l 9 0xdadc2a528ae578a82065934d208) (n 20 (l 9 0xd6ac2de7978ae0896582065934d) (n 42 (l 9 0xdade5e28be08a2896582065934d) (l 10 0xdb5b70ae5e5e28be08a2882065934d)))) (n 5 (n 43 (l 9 0xdb6b70720c8d78aec8a28659492) (l 10 0xdadc2a528725817c8d78aec8659492)) (n 20 (n 30 (l 8 0xd6ac2d725817e0865949234d) (n 48 (l 9 0x817c8dec8e79d7596565949228a) (n 8 (l 9 0xd6a95c817c8de79b6d65949228a) (l 10 0xecdcb8d6a95c817e79b6d65949228a)))) (n 30 (n 48 (l 9 0xdb5ae55e0a2865949234d2cb208) (n 43 (l 9 0xd75dad81ce08a2865949234d2cb) (l 10 0xdadd6a95c817e08a2865949234d2cb))) (n 48 (l 10 0xdb5ae55e0c8d2caec8e79a28659492) (n 43 (n 59 (l 9 0xe32d75dad81ce79a2865949228a) (l 10 0xd75dad81cc8d2cae08e79a28659492)) (n 59 (l 10 0xe32dadd6a95c817e79a2865949228a) (l 11 0xdadd6a95c817c8d2cae08e79a28659492)))))))))))))))))

private theorem c98 : P 1111805410544069949 12 := chk_P d98 1111805410544069949 12 (by decide +kernel)

private def d100 : Cert :=
  n 41 (n 23 (l 9 0xe05cf7d6ce9c89e28169434c3cf) (n 26 (l 9 0xeb7e05cc0d6cae228171d34c3cf) (n 0 (l 9 0xdeee0504ab2b79d71b44d3033cf) (n 5 (n 28 (l 7 0xdeeb2c29ead444d3033cf) (n 12 (l 8 0xaeb89e754b0aeb76db4513cf) (n 30 (l 8 0xebadeeb2cad444d6db3cf0c3) (l 9 0xebadeeae251d44db0a6db3cf0c3)))) (n 28 (n 10 (l 8 0xcf3dee303ad4351e38d753cf) (n 12 (l 8 0xdf3d6cad4e3879e4513cf041) (l 9 0xdeed6cad444dcc3e3879e3cf041))) (n 10 (n 12 (l 8 0xeb8df3ae251dd756db4513cf) (l 9 0xeb8deeae251d44dcc3d756db3cf)) (n 12 (n 43 (l 8 0xeb8df379dd756db4513cf041) (l 9 0xeb8df3d6c89e7546db4513cf041)) (n 43 (l 9 0xeb8dee79d44dcc3d756db3cf041) (l 10 0xeb8deed6c89e75444dcc36db3cf041))))))))) (n 46 (n 59 (l 9 0xeb81750338ab51d72049110a3cf) (n 0 (n 4 (l 8 0xb2b81c75e491e383cf0c3041) (l 9 0xe0504ab2b79d7206d244d3cf0c3)) (n 5 (n 28 (l 7 0xb2c29ead449244d3cf0c3) (n 30 (l 8 0xb2cad46d244deba8203cf0c3) (l 9 0xae251d6d244db0aeba8203cf0c3))) (n 28 (l 9 0xd6cad4491344cc379e281e383cf) (n 10 (l 9 0xeb8ae251d6d244dcc3d758203cf) (n 43 (n 4 (l 8 0xeb879d491cc3d758203cf041) (l 9 0xeb879d6d244dcc3d758203cf041)) (n 4 (l 9 0xeb8d6c89e754491cc38203cf041) (l 10 0xeb8d6c89e7546d244dcc38203cf041)))))))) (n 0 (n 59 (n 17 (l 8 0xe38bca144aea75c80cb6d3cf) (n 32 (n 47 (l 7 0x144b6daaaa2875d4923cf) (l 8 0xaeae0510ab6da2875d4923cf)) (n 47 (l 8 0x75c48c144b6daaaa2869a3cf) (l 9 0xaea75c48ce0510ab6da2869a3cf)))) (n 4 (n 26 (l 8 0xe2faeab6db2875c48c3cf041) (n 12 (l 8 0xe2fb6caea79e75ca113cf041) (l 9 0xe2fb6caea81c75e491a033cf041))) (n 26 (n 44 (l 7 0xe2f34c4b775c141aaa3cf) (n 47 (l 8 0x75cdf748c141b6daaaa283cf) (l 9 0xaea75cdd230de0504ab6da283cf))) (n 47 (l 9 0xa110cc4b7b2d81c75e141aaa3cf) (n 12 (l 9 0xe0504ab2daea79d71ba11df73cf) (n 44 (n 18 (l 8 0x81c75ee38141aaa3cf34d0c3) (l 9 0xde079d71b44de38141aaa3cf0c3)) (n 17 (l 9 0xaeade0e0504a79d71bb6d3cf0c3) (n 28 (l 9 0xaeae3814129edd2a03b6d3cf34d) (l 10 0xaeade0e0504a79d49ba03b6d3cf34d))))))))) (n 3 (n 47 (l 9 0xb6ceaa72089e754491dc41413cf) (n 4 (n 28 (l 8 0xb6cd6aad4491e3879e3cf041) (n 43 (l 8 0xeb879d491d75b6d8203cf041) (l 9 0xeb8ab5b2d89e7544918203cf041))) (n 28 (l 9 0xb6cd6ae3814129ead4dd244d3cf) (n 43 (l 9 0xeb8175de004a79d49b44db6d3cf) (n 5 (l 9 0xeaab6db0a7a2de049b75444d3cf) (l 10 0xeb8ab5b2dde089e49b75444d2813cf)))))) (n 27 (n 43 (l 9 0xeb8175cedde030d46804a79d3cf) (n 5 (l 9 0xa2251d78ab2deaade030d4653cf) (n 40 (l 9 0xeb8ab5cedde079d30d2819653cf) (n 10 (l 9 0xeb8ab5cedde030d4657548a23cf) (n 42 (l 9 0xb6cde030d46589e754e383cf041) (l 10 0xeb8d6cb73de030d46589e7543cf041)))))) (n 43 (n 55 (l 9 0xe3817504a79a46875c34cb6d3cf) (n 5 (l 9 0x81aecd312468eba71d78ab6d3cf) (n 13 (n 28 (l 8 0xced79a281e38d75a284923cf) (l 9 0xeb8ced81a79d281d75a284923cf)) (n 30 (l 9 0xeb8ced720312468d753cf104041) (l 10 0xeb8ced81a31246871dec1284d753cf))))) (n 17 (n 5 (l 9 0xdf7ede2afb2d89ceaa75480c3cf) (n 10 (l 8 0xef7eb8ab5ced72275480c3cf) (n 55 (l 9 0xe2fb6cd6a79e89c7543cf30c041) (n 28 (n 44 (l 8 0xe2fcea79e5143cf30c104041) (l 9 0xe2fd6aced79eec15143cf30c104)) (l 10 0xeb8bf5ab3b6c89e75480cec13cf104))))) (n 55 (n 10 (l 9 0xe05d6aa2272551a75734cb6d3cf) (n 29 (l 9 0xe2fb6cd6aa2234c14196569a3cf) (n 53 (n 34 (l 8 0x69434ce38b6d9655d73cf041) (l 9 0xa1469e95c34ce38b6d5d73cf041)) (n 34 (l 9 0xe2fb6c69434c141aaa9655d73cf) (l 10 0xe2fb6ca1469e95c34c141aaa5d73cf))))) (n 5 (n 28 (l 9 0xecdbca79a528b2d312aaa5d73cf) (n 30 (l 8 0xb6ceaa817a14bcd3129653cf) (n 44 (l 9 0x8205dd694eaabcd3129658a23cf) (n 12 (l 9 0xeaaa2251a757bcaefbb6d9653cf) (n 20 (l 9 0xeaa817ecdbcab6d9658a24923cf) (l 10 0xeaaa2275781aecdbcab6d9654923cf)))))) (n 10 (n 28 (l 9 0xd6aceda2851aecd312e385d73cf) (n 12 (l 9 0xeb8ab5ceda2251a757efb9653cf) (n 20 (l 9 0xeb8ab5ced817ecd9658a24923cf) (l 10 0xeb8ab5ceda2275781aecd9654923cf)))) (n 28 (n 13 (n 44 (l 8 0xcea79e694e385d74923cf041) (l 9 0xd6aceda1469ee385d74923cf041)) (n 44 (l 9 0xe2fcea79e69448c5d73cf104041) (l 10 0xe2fd6aceda1469e48cec15d73cf104))) (n 13 (n 20 (n 42 (l 8 0xb6c89e817e389654923cf041) (l 9 0xeb8d6cb7389e8179654923cf041)) (n 30 (l 9 0xeb8ab5cedb288179654923cf041) (n 42 (l 9 0xb6ca2275781ae389654923cf041) (l 10 0xeb8d6cb73a2275781a9654923cf041)))) (n 30 (n 42 (l 9 0xe2fb6c817a143129653cf104041) (n 44 (l 9 0xeb8bf38173129655143cf104041) (l 10 0xeb8bf5ced817a143129653cf104041))) (n 44 (n 32 (n 42 (l 8 0xe2f7549658a24923cf104041) (l 9 0xeb8bf37549658a24923cf104041)) (n 20 (n 42 (l 8 0xe2f48c9658a25d73cf104041) (l 9 0xeb8bf348c9658a25d73cf104041)) (n 42 (l 9 0xe2f75748c9658a269a3cf104041) (l 10 0xeb8bf375748c9658a269a3cf104041)))) (n 20 (n 42 (l 9 0xe2f817312ec1b6d9658a23cf104) (l 10 0xeb8bf5ced817312ec19658a23cf104)) (n 32 (n 42 (l 9 0xe2fa22ec1b6d96575d4923cf104) (l 10 0xeb8bf5ceda22ec196575d4923cf104)) (n 42 (l 10 0xe2fa2275748cec1b6d96569a3cf104) (l 11 0xeb8bf5ceda2275748cec196569a3cf104)))))))))))))))))

private theorem c100 : P 984317055049577531 12 := chk_P d100 984317055049577531 12 (by decide +kernel)

private def d102 : Cert :=
  n 47 (n 30 (l 9 0xb6c5aa720e99014dc43031413cf) (n 58 (l 9 0xcac920b56754303ec11448a23cf) (n 28 (n 59 (l 8 0xaa4b67144500cb26593cf30c) (l 9 0xcacaa4b67dc43031415006593cf)) (n 45 (n 55 (l 8 0x8a265d500303141cb2aaa3cf) (n 0 (l 8 0x759820303ec1144cb2aaa3cf) (l 9 0x899754820303ec1144cb2aaa3cf))) (n 59 (n 0 (l 8 0x759924a9680c144cb29e73cf) (l 9 0x899924a9675480c144cb29e73cf)) (n 32 (n 0 (l 8 0xcac759a961041419e73cf0c3) (l 9 0xcac899a967541041419e73cf0c3)) (n 0 (l 9 0xcac759924a96dc43031419e73cf) (l 10 0xcac899924a96754dc43031419e73cf)))))))) (n 30 (n 42 (n 4 (l 8 0xb6c81c303500e386593cf041) (l 9 0xb6cde071b303e381415006593cf)) (n 51 (l 9 0xeb87168296c432ed6cad43cf041) (n 58 (l 9 0xd6ca6011bbaeb56ad43031413cf) (n 4 (n 12 (l 8 0xd4052bb2de3859c6593cf041) (n 22 (n 0 (l 7 0xb2bbae8206593cf0c3041) (l 8 0xd6cad4bae8206593cf0c3041)) (n 44 (l 8 0x81c500e38bae6593cf0c3041) (l 9 0xbadd4052b81ce386593cf0c3041)))) (n 32 (n 5 (l 8 0xb2bbaeb565006db6593cf0c3) (n 44 (l 8 0xe16500bae6db6593cf0c3041) (l 9 0xe16b6ed4052b6db6593cf0c3041))) (n 45 (l 9 0xd4052b71b303e38141df76593cf) (n 5 (l 9 0xdeeb2b6db716303500a696593cf) (n 0 (l 9 0xdeeb2be1671b303a696593cf041) (l 10 0xdeed6ce1671bad4303a696593cf041))))))))) (n 42 (n 44 (n 28 (l 8 0xdc4303e381415009e76593cf) (n 4 (n 0 (l 7 0x759820303e389e73cf041) (l 8 0x899754820303e389e73cf041)) (n 0 (l 8 0xde0759303e381419e76db3cf) (l 9 0xde0899754303e381419e76db3cf)))) (n 4 (n 28 (l 8 0xe32b67303ec1500e796593cf) (n 0 (l 8 0xe32b67759820303ec1e793cf) (l 9 0xe32b67899754820303ec1e793cf))) (n 28 (l 9 0xef7e45e32b670cc04a5006593cf) (n 59 (l 9 0x8a265d500e45e32b6780c3cf28a) (n 5 (l 9 0x8a265d500b67de0c9b3033cf28a) (n 0 (l 9 0xb67de0e38c9b759303281e793cf) (l 10 0xb67de0e38c9b899754303281e793cf))))))) (n 44 (n 28 (l 9 0xdee129e24303cd90141419e73cf) (n 51 (n 32 (l 8 0xea7e167546c4bae8a23cf041) (l 9 0xea7a446e4e16754b8c8a23cf041)) (n 58 (n 4 (l 8 0x920754bae3038a25963cf041) (l 9 0xa6091b754bae3031418a25963cf)) (n 4 (n 12 (l 8 0x8a265d500924e169e73cf041) (n 0 (l 8 0x920759e16bae9e73cf0c3041) (l 9 0x920899e16754bae9e73cf0c3041))) (n 32 (n 0 (l 8 0x759e16141bae9e76db3cf0c3) (l 9 0x899e16754141bae9e76db3cf0c3)) (n 56 (n 0 (l 8 0xdee759303a699e76db3cf041) (l 9 0xdee899754303a699e76db3cf041)) (n 0 (l 9 0xdee91b759303141a699e75963cf) (l 10 0xdee91b899754303141a699e75963cf)))))))) (n 51 (n 28 (l 9 0xefba44281d67e24ad4b8ce793cf) (n 4 (l 9 0xeb99f5b8c824ae251de16ec13cf) (n 32 (l 9 0xeb99f5ae251dedbe1604abae3cf) (l 10 0xeb99f5ee96e4ae251de16b8c04a3cf)))) (n 58 (n 41 (l 9 0xae251d91bd4504abae3035963cf) (n 27 (l 9 0xae251dbaeb56d4504a8203033cf) (l 10 0xec12841750ccbb2824ae251db563cf))) (n 4 (n 28 (n 39 (l 8 0xcaee24303ec1500e796593cf) (n 46 (l 8 0xd4052be240c3ec1e796593cf) (l 9 0xe3292dd4052b303ec1e796593cf))) (n 45 (n 0 (l 8 0xe32759820303ec1e79aeb3cf) (n 3 (n 20 (l 7 0xe32899e79d758203cf041) (l 8 0xe32ae265de79d758203cf041)) (l 9 0xaeb899754e3280cec1e79d753cf))) (n 0 (l 9 0xcaeae7920759e16303ec1e793cf) (n 12 (n 43 (l 8 0x759cb2924e16ec1e79d753cf) (l 9 0xd67899cb2924e16754ec1e793cf)) (n 43 (l 9 0xcae920759e160c3ec1e79d753cf) (l 10 0xcaed67920899e167540c3ec1e793cf)))))) (n 28 (n 5 (n 45 (l 8 0xef70ccaeb500cb26593cf28a) (n 46 (l 8 0xae7a69ec35009246593cf28a) (l 9 0xef7a72ae70cc5009246593cf28a))) (n 45 (l 9 0xef7e32d4052b0cc04ae796593cf) (n 59 (n 0 (l 8 0xae7cb2e24b8ce796593cf28a) (l 9 0xd67cb2e24ad4b8ce796593cf28a)) (n 46 (n 0 (l 8 0xae7e24281e79a696593cf0c3) (l 9 0xd67e24ad4281e79a696593cf0c3)) (n 0 (l 9 0xca9ae7e24303281e79df76593cf) (l 10 0xca9d67e24ad4303281e79df76593cf)))))) (n 45 (n 5 (l 9 0xefbde0303ae265d5006f23cf28a) (n 59 (l 9 0xaeb899754035e3280ce793cf28a) (n 0 (l 9 0xde0e38c9b759303281e79aeb3cf) (n 12 (n 20 (l 8 0xe38c9b899281e79df7d753cf) (l 9 0xae265de38c9b281e79df7d753cf)) (n 20 (l 9 0xde0e38c9b899281e79d753cf0c3) (l 10 0xae2de065de38c9b281e79d753cf0c3)))))) (n 59 (n 56 (l 9 0xd67ae2014759bae320e793cf28a) (n 0 (l 9 0xae7cb2b8c824759e455963cf28a) (n 43 (l 9 0xe79175cb2b8c8247595963cf28a) (l 10 0xe45d67cb2b8c8248997545963cf28a)))) (n 5 (n 32 (n 20 (l 8 0xbaec9b8999e75963cf28a0c3) (l 9 0xae7baec9b7598805963cf28a0c3)) (n 20 (l 9 0xdeeca96e48993039e75963cf28a) (l 10 0xdeeca9ae76e47593038805963cf28a))) (n 32 (n 0 (l 9 0xae7baec9b759e16281e793cf0c3) (n 43 (l 9 0xbaec9b759e16281e79d753cf0c3) (l 10 0xd67baec9b899e16754281e793cf0c3))) (n 50 (n 0 (l 9 0xae7759303281e79df79245963cf) (n 43 (l 9 0x759303281e79df7d759245963cf) (l 10 0xd67899754303281e79df79245963cf))) (n 0 (l 10 0xdeeae791b759e16303281e79a693cf) (n 43 (l 10 0xdee91b759e16303281e79d75a693cf) (l 11 0xdeed6791b899e16754303281e79a693cf)))))))))))))))

private theorem c102 : P 1129557524518835259 12 := chk_P d102 1129557524518835259 12 (by decide +kernel)

private def d104 : Cert :=
  n 58 (n 23 (l 9 0xd75173b0a07020c3647a26943cf) (n 26 (l 9 0xd75173b0a07020c364ae275d3cf) (n 12 (l 9 0xae251d78ab3517307091b5963cf) (n 30 (l 9 0xd6cad458d141c03cc8bae6db3cf) (n 1 (l 9 0xd6cae251d91b356208cc3bae3cf) (l 10 0xae251d91b356b0ad45c03cc8bae3cf)))))) (n 23 (n 5 (n 30 (l 8 0xc1cd9434d308df7b2c6593cf) (n 34 (l 8 0x69490db0a308df7c309e73cf) (l 9 0xc1cd9469990db0a308df79e73cf))) (n 30 (l 9 0xd6ce08df7cd9d942cf30d71cc01) (n 11 (l 9 0xe08cf7e6cdb6d6765a90d71cc01) (n 8 (n 34 (l 8 0xe79b0a070d6769490ddf73cf) (l 9 0xe6cd67281c1cd9469990ddf73cf)) (n 25 (l 9 0xe6cd67e24281c1cd9434cdf73cf) (l 10 0xe6c281c1c8b6df3d67e2451a34c3cf)))))) (n 26 (n 5 (l 9 0xda2030ae771d90db0a308df73cf) (n 34 (l 9 0x90d308e3004ab39cf7d6775d3cf) (n 44 (n 48 (l 7 0xdf320c3642cfdb69e775d) (n 8 (l 8 0x75c90d3cbdf7db69e7041000) (l 9 0xe2475c34c2cfdf7cc0db69e7041))) (n 48 (l 9 0xdb5df39eb20c3643cf2cae7975d) (n 8 (l 9 0xae775c90d3cb281db6d40e79df7) (l 10 0xdf7cc0d769ebe2475c34c2cf281e79)))))) (n 34 (n 5 (l 9 0xdee91b356754b0ac033089e73cf) (n 12 (l 9 0xdf3e79b0a070d6791be167543cf) (n 56 (l 9 0xdeee6cd67754cc32816db3cf34d) (l 10 0xdeee6cd6791b356754281c03cc83cf)))) (n 5 (n 12 (n 20 (l 8 0xb0a7a791bc30716df76593cf) (n 28 (l 8 0xae7b0a7a4df7db66593cf000) (n 30 (l 8 0xb2bc00df7db66db6595963cf) (l 9 0xae791b759b0ac00df7db65963cf)))) (n 20 (n 28 (l 8 0xdeeb0a7a790d6593cf2080c3) (l 9 0xdeeb0a7a791b356c036593cf208)) (n 28 (n 30 (l 8 0xdeeb2bd836593cf34d208000) (l 9 0xdeeae790db0ad836593cf208000)) (n 30 (l 9 0xdeeb2b58dd83c006db6593cf208) (l 10 0xdeeae791b759356b0ad83c003cf208))))) (n 12 (n 30 (l 9 0xdb5b2b500e1671bdf7cd9c013cf) (n 0 (n 28 (l 8 0xe6cae7e24281df7db66593cf) (l 9 0xe6cae791b759e16281df7db63cf)) (n 28 (l 9 0xdb6d67ad4b39e24df7cd92813cf) (n 44 (l 8 0xdf365d53691be16c019e73cf) (n 20 (l 9 0xd6791bdf7cd9c30e1604ae793cf) (l 10 0xdb5df39eb65d91bc30e1604ae793cf)))))) (n 20 (n 30 (l 9 0xdeed6c71b58de08659cc3c013cf) (n 48 (l 9 0xdeed6791b356e79b0a659cc83cf) (n 51 (l 8 0xe246dc58de6cd67281bae3cf) (n 22 (l 9 0xdeee6cd6791b2816593cf2080c3) (l 10 0xdeee6cd6771b90de082816593cf0c3))))) (n 30 (l 10 0xdeeb2b71be08d83d40cd958d3cbc01) (n 48 (l 10 0xdb5dee9eb91b759356e79b0a2cfcc8) (n 51 (l 10 0xe6cae7d76e3858d91b71d3cb281bae) (n 44 (n 22 (l 9 0xdee91b7593cbd839e7208041000) (l 10 0xdee71b75990d3cbe08d839e7041000)) (n 22 (l 10 0xdeeae791b7593cbd83281d40e79208) (l 11 0xdeeae771b75990d3cbe08d83281d40e79))))))))))))

private theorem c104 : P 570084222645091627 12 := chk_P d104 570084222645091627 12 (by decide +kernel)

private def d106 : Cert :=
  n 58 (n 59 (l 9 0xd75173ae292051d59210ac303cf) (n 4 (l 9 0xaeb89e754b35920592cc3c013cf) (n 30 (l 9 0xd6cad46d258d141c03cc88203cf) (n 1 (l 9 0xd6cae26d258d92051d208cc33cf) (l 10 0xae26d258d92051db0ad45c03cc83cf))))) (n 59 (n 0 (l 9 0xae7e45e2481c759592db610a3cf) (n 5 (l 9 0xdb6899754730ae78245923cf28a) (n 28 (l 9 0xdb6d67ad4e24cd910ae794923cf) (n 54 (l 9 0xe30ae7920cf365d592e793cf28a) (l 10 0xd67ae251d673e30920592284e793cf))))) (n 5 (n 28 (n 20 (l 8 0xb0a7a790d6594923cf2080c3) (n 30 (l 8 0xb2bd836594923cf34d208000) (l 9 0xae790db0ad836594923cf208000))) (n 30 (n 20 (l 8 0x6d258dc03b2c8206593cf208) (l 9 0xb2b6d258dd83c008206593cf208)) (n 20 (l 9 0x6d258d920899b0ac039e73cf208) (n 34 (l 9 0x6d258d920b0ac039e775d3cf208) (l 10 0xae76d258d920759b0ad83c003cf208))))) (n 34 (n 4 (l 9 0xe6cd67e38920754592cc3c013cf) (n 36 (l 8 0xe6cd67754592281c03cc83cf) (n 22 (l 9 0xe6cd67754281c03cc88206db3cf) (n 44 (l 9 0x7546d2e08cc3c019e78203cf34d) (n 48 (l 9 0xd677546d2cc8e798203cf34d28a) (l 10 0xd677546d2e08cc3281e798203cf34d)))))) (n 4 (n 48 (l 8 0xd6cae7e5e7546739205922cf) (n 20 (n 22 (l 8 0xe79b359de920659cc33cf041) (n 30 (l 8 0xd6c81c659cc3e384923cf041) (l 9 0xe6cd67e2481c659cc34923cf041))) (n 30 (l 9 0xb2b81ce385923cbd40659cc3041) (l 10 0xe6cae7e2481c7595923cbd40cc3041)))) (n 20 (n 36 (l 9 0xe6cd6771c592281c03659cc83cf) (n 22 (n 10 (l 8 0xd67c03659cc8e798206db3cf) (n 51 (l 7 0xe79b359dec018206db3cf) (n 30 (l 8 0xd6c0c3c018206db6593cf208) (l 9 0xe6cd670c3c018206db6593cf208)))) (n 48 (l 9 0xe6cd6778a6d2659cc88203cf34d) (n 10 (l 9 0xd6781c6d2e08659cc3e793cf34d) (n 51 (l 9 0xe79b359de81c6d2e383cf34d041) (n 27 (n 30 (l 8 0xd6ce088206593cf34d0c3041) (l 9 0xe6cd67e088206593cf34d0c3041)) (n 30 (l 9 0xd6c81ce086594923cf34d0c3041) (l 10 0xe6cd6781ce086594923cf34d0c3041)))))))) (n 28 (n 10 (l 9 0xae7e08d83d40cd990de794923cf) (n 51 (l 9 0xe79b2b9ded76e3890d3cb492041) (n 53 (l 9 0xe5e90d3cbe08aeb6594920c3041) (n 30 (l 9 0xb2b3cbe08d8365949234d041000) (l 10 0xe6cae790d3cbe08d83659492041000))))) (n 30 (l 10 0xb2be08d83d40cd96d258d3cbc01820) (n 36 (l 10 0xd75d83c009eb04ab397595922cfcc8) (n 44 (l 10 0x7596d258d3cbe08d83cc0c019e7820) (n 48 (l 10 0xdb59eb7596d258d3cf2cacc8e79820) (n 51 (l 10 0xdb59eb6d2e3858d3cb281e7982075d) (l 11 0xae77596d258d3cbe08d83281d40e79820))))))))))))

private theorem c106 : P 1110445813405101371 12 := chk_P d106 1110445813405101371 12 (by decide +kernel)

private def d108 : Cert :=
  n 28 (n 30 (l 9 0xdb6d6ca14ad710d3122cfe38041) (n 44 (l 9 0xe3890d13651a3122cf9e75d7041) (n 11 (l 9 0xdb59e810d938ad7e7969a492041) (n 13 (l 9 0xdb59e851aad7281e79e384923cf) (l 10 0xec1284db59e893851aad748ce793cf))))) (n 30 (n 11 (l 8 0x6d210d5b8db5b28ae55e0c01) (n 22 (l 8 0xd6ca14dbaae511b80cc013cf) (n 43 (l 8 0xeb8db56d210d320c01a283cf) (n 54 (l 8 0xb288176d230de38c019653cf) (l 10 0x8205db48c344eb8d6ca14c019653cf))))) (n 11 (n 36 (l 8 0xd759ebb395dd69a592d84c01) (l 10 0xe6ca27d766d210d5b8ae56a05ddc01)) (n 27 (n 43 (l 9 0xeb9db5e3058d32004aa2875d3cf) (n 40 (l 9 0xeb9db5e3058d32004a96575d3cf) (n 54 (l 9 0xe6c281c3858d3209e796575d3cf) (n 44 (l 9 0xe38ea758d320754c019658a23cf) (l 10 0xeb99f5e3058d32075404a9658a23cf))))) (n 43 (n 13 (l 9 0xeb9db5e3081a04aa2875d4923cf) (n 56 (l 9 0xec1284db581a312e79a2875d3cf) (n 1 (l 9 0x82069648ceb9928d75d8475d3cf) (n 32 (l 9 0xeb9db559210aefbc30a2875d3cf) (l 10 0xeb9db5a2469648c10aefbc3075d3cf))))) (n 13 (n 20 (n 44 (l 8 0xe38ea7817c019658a24923cf) (l 9 0xeb99f5e3081704a9658a24923cf)) (n 44 (l 9 0xe38ea7da275781ac019654923cf) (n 58 (l 9 0xa2275781ac3004ad759654923cf) (n 1 (n 23 (n 34 (l 7 0xd67e79e3896569a4923cf) (l 8 0xdb59e8e79e3896569a4923cf)) (n 34 (l 8 0xd6781ae79e3896575d4923cf) (l 9 0xdb59e881ae79e3896575d4923cf))) (n 23 (n 34 (l 8 0xe30d67e7996569a4923cf28a) (l 9 0xdb5e309e8e7996569a4923cf28a)) (n 34 (l 9 0xe30d6781ae7996575d4923cf28a) (l 10 0xdb5e309e881ae7996575d4923cf28a))))))) (n 40 (n 22 (l 9 0xeb9db510aefb07080c96575d3cf) (l 10 0xec1c38eb9284db575781a3129653cf)) (n 54 (n 22 (l 9 0xefbe79b0a07096480c9e775d3cf) (l 10 0xefb04ab39c3892575781a3129e73cf)) (n 22 (l 10 0xeb99f5b3b07096475480c2848a23cf) (n 32 (n 44 (l 9 0xe38ea7754c019658a24923cf104) (l 10 0xec1c38eb99f57542849658a24923cf)) (n 44 (l 10 0xe38ea792569475748cc018a23cf104) (l 11 0xec1c38eb99f592569475748c2848a23cf)))))))))))

private theorem c108 : P 1108195250583944210 12 := chk_P d108 1108195250583944210 12 (by decide +kernel)

private def d110 : Cert :=
  n 27 (n 44 (l 9 0xc300e589e75458d8203080453cf) (n 3 (n 30 (l 8 0xad4b6d58dd751418203cf208) (l 9 0xae251db6d58dd4504a8203cf208)) (n 1 (n 12 (l 7 0xa2889e754ae5b56d753cf) (n 20 (l 8 0x89eb6d58dd759658203cf208) (l 9 0xa22ae579db6d58dd758203cf208))) (l 10 0xc2da22ae551d58d78a820308d453cf)))) (n 3 (n 10 (l 9 0xae2c8db6d92051d592d453cf208) (n 13 (n 43 (l 8 0x79dd75141b6d8204923cf208) (l 9 0xd75b2d89e7541418204923cf208)) (l 10 0xd6fae251d7b2b2d9205922041413cf))) (n 13 (n 43 (l 9 0xc2d81ad4504a79da284923cf208) (n 30 (l 9 0xd6cb70141817a149654923cf208) (n 44 (n 1 (l 8 0x8205dd6949658a24923cf208) (n 20 (l 8 0x817c309658a24923cf208145) (l 9 0x75781ac309658a24923cf208145))) (n 1 (n 20 (l 8 0x817d75b6d9658a24923cf208) (l 9 0xa2275781ad75b6d9654923cf208)) (n 20 (l 9 0xc2d817d459658a24923cf28a208) (l 10 0xc2da2275781ad459654923cf28a208)))))) (n 30 (l 10 0x817592308105070b6cd6fa14ae53cf) (n 44 (n 32 (l 9 0x754592c30045108bef9658a23cf) (l 10 0x694757592308105070964bef8a23cf)) (n 43 (n 1 (l 9 0x81a3125ad928204d75cb275d3cf) (n 4 (n 22 (l 8 0xa2480cefbd75cb2c3075d3cf) (l 9 0xc2d92881a312efbd75cb275d3cf)) (n 12 (l 9 0xc2d92859ad45efbcb275d3cf28a) (l 10 0xc2d92881a592ec8d45cb275d3cf28a)))) (n 1 (n 22 (l 8 0xd6f964a2251d80c204cb23cf) (n 32 (l 9 0xd6fa2251d204cb2b6d9654923cf) (l 10 0xd6fb6d925a2251a75748c204cb23cf))) (n 22 (n 4 (l 9 0xd6f964a2251d80cefbcb2c303cf) (l 10 0xec8320925a2251dbcad45cb2c303cf)) (n 32 (n 4 (l 9 0xd6fc2da2251defbcb29654923cf) (l 10 0xc2da2251dbcaec8d45cb29654923cf)) (n 4 (l 10 0xd6fc2d925a2251a75748cefbcb23cf) (l 11 0xc2d925a2251a757ec8312bcad45cb23cf))))))))))

private theorem c110 : P 587078965552002362 12 := chk_P d110 587078965552002362 12 (by decide +kernel)

private def d112 : Cert :=
  n 34 (n 48 (l 9 0xe45d67de075458db0a3089653cf) (n 5 (l 9 0xb67de0754aaa58db0a9433083cf) (n 12 (l 9 0xe6cb67d6a5b8754281df79653cf) (l 10 0xe6cb67d6ade075458de089432813cf)))) (n 20 (n 48 (n 12 (n 30 (l 7 0xb2cd45df79656595963cf) (l 8 0xe45d67b0adf79656595963cf)) (n 30 (l 8 0xde058db2cd459656593cf208) (l 9 0xe45d67de058db0a9656593cf208))) (n 5 (n 12 (l 8 0xb2cb6778a5aadf79656593cf) (n 22 (l 7 0xb0a7a7de09436593cf208) (n 10 (l 8 0xb67de0943aaa6593cf34d208) (l 9 0xb6cde09de943aaa6593cf34d208)))) (n 12 (n 44 (l 8 0xe385aa9dedf79656593cf041) (l 9 0xe5e9edd6a5b8281df79656593cf)) (n 22 (l 9 0xe79b359dede09432816593cf208) (n 44 (l 9 0xde09dee08943aaa6593cf34d041) (l 10 0xe5e9edd6ade0e089432816593cf34d)))))) (n 44 (n 12 (l 9 0xe30a961410259de759df7db63cf) (l 10 0xd83940c2ade09de7590452cf58de08)) (n 48 (l 10 0xe45d769e8ae5de075978a2cf58d308) (n 5 (n 3 (l 9 0xb67aeade075958d78a3cf208000) (l 10 0xdadaea9e8de075958d78a3089403cf)) (n 12 (n 39 (l 9 0xe385aa759281940e79df7db63cf) (n 22 (l 9 0xdb6d4096be5e759281df7a283cf) (n 30 (n 53 (l 8 0xae5e38df7b6da286593cf041) (l 9 0xdadaea940e38df7a286593cf041)) (n 53 (l 9 0xae5759281e79e38df7b6da283cf) (l 10 0xdadaea759281940e79e38df7a283cf))))) (n 39 (l 10 0xde0759aaa58d3cbe08d83281940e79) (n 22 (l 10 0xdb6d4096b0e8de0e5e7593cb281208) (n 3 (l 10 0xaeade0e5e7593cbe08281d40b6d34d) (n 10 (n 53 (l 9 0xae5de0759e08e79b6da283cf34d) (l 10 0xdadaeade0759e08940e79a283cf34d)) (n 53 (l 10 0xae5de0e5e7593cbe08b6da2834d041) (l 11 0xdadaeade0e5e7593cbe08940a2834d041)))))))))))

private theorem c112 : P 279572432402038059 12 := chk_P d112 279572432402038059 12 (by decide +kernel)

private def d113 : Cert :=
  n 30 (n 22 (n 3 (l 8 0xd6fb2b500de02cf108141659) (n 20 (l 9 0xde0308105070befd6c9656593cf) (l 10 0xde0308136d45beb940c01b282cf659))) (n 48 (n 4 (l 8 0xbefd6ca14ae55e03122cf659) (l 10 0xd94a2cae55e0dd2d452cfbcd308659)) (n 12 (n 43 (l 9 0xdc4dade38141d40a2871c6593cf) (n 53 (l 9 0x95ca14dc4e38b6d6595d73cf041) (n 0 (l 9 0xe2fdc4dadb28141aaa71c6593cf) (n 4 (l 9 0xe2fb6c95ca14aaa6595d73cf041) (n 5 (n 20 (l 8 0xb6c95cdf7befaaa6595d73cf) (l 9 0xdadb2895cdf7befaaa6595d73cf)) (n 20 (l 9 0xe2fb6c95cdf7aaa6595d73cf041) (l 10 0xe2fdadb2895cdf7aaa6595d73cf041))))))) (n 43 (l 10 0xdad0e881cdd2e0810d3cb141d40659) (n 53 (n 3 (l 9 0x81cdd25142cfe0810db6d659041) (l 10 0x95c817a14dd22cfe0810db6d659041)) (n 4 (n 0 (l 9 0xe2fb6c81c3cba03aaa659492041) (n 3 (l 9 0xe2fb6c81c5142cfaaa659492041) (l 10 0xe2fb6c95c817a142cfaaa659492041))) (n 3 (l 10 0xb6c81cdd2bcd3cbe08141500aaa659) (n 20 (l 10 0xb6c95c817dd2bcde08141aaa6593cf) (n 5 (n 32 (l 9 0xdadb28bcd940aaa6594923cf208) (l 10 0xdadb2895c017dd2bcdaaa6593cf208)) (n 32 (l 10 0xdadb28bcd3cbe08940aaa659492041) (l 11 0xdadb2895c017dd2bcd3cbe08aaa659041))))))))))) (n 3 (n 5 (n 43 (n 22 (l 8 0xdf7824759cb23cf28a208000) (l 9 0xc8d92d81c759dd23cf28a208000)) (n 22 (n 0 (l 8 0xcac2afdf78247599e73cf208) (l 9 0xcac2afdf78248997549e73cf208)) (n 36 (l 9 0x89c759500cac2afdd29e73cf208) (n 28 (n 44 (l 8 0xdd2bcd500aaa9e76593cf208) (l 9 0xb67dd2c8dbca500aaa6593cf208)) (n 44 (n 0 (l 8 0x759820dd2bcdaaa9e73cf208) (l 9 0x899754820dd2bcdaaa9e73cf208)) (n 0 (l 9 0xb67759820dd2c8dbcaaaa3cf208) (l 10 0xb67899754820dd2c8dbcaaaa3cf208))))))) (n 22 (n 10 (n 0 (l 8 0xae7df7824759e79cb23cf208) (n 43 (l 8 0xdf7824759e79d75cb23cf208) (l 9 0xd67df7824899754e79cb23cf208))) (n 43 (l 9 0xdf78247593cb108d40e79cb2041) (n 53 (l 9 0xdf78248997542cf108e79cb2041) (n 11 (l 9 0xcace6fdf78247591089e7041000) (n 0 (l 9 0xcace6fdf78247591089e73cf041) (l 10 0xcace6fdf78248997541089e73cf041)))))) (n 43 (n 4 (l 9 0xe3292d81c7593cbd40e79492041) (l 10 0xc8d92d81c759dd23cbe08281d40e79)) (n 10 (n 36 (l 9 0x89c759500d67dd2e79cb23cf208) (n 0 (l 9 0xb6781c759dd2c8de08e79aaa3cf) (l 10 0xb67d6a81c899754dd2c8de08e793cf))) (n 36 (l 10 0x89c759500cace6fd67dd22cf108041) (n 53 (n 4 (l 9 0xe3281c8997542cfe79b6d492041) (l 10 0x81c899754dd22cfc8de08e79b6d041)) (n 34 (n 4 (n 44 (l 8 0xe2f754aaa9e78204923cf041) (l 9 0xe6fe32b67754aaa8204923cf041)) (n 44 (l 9 0x754820dd2bcde08aaa9e73cf041) (l 10 0xe6f372b67754820dd2e08aaa3cf041))) (n 4 (n 20 (n 44 (l 8 0xe2f81caaa9e76594923cf041) (l 9 0xe6fe32b6781caaa6594923cf041)) (n 44 (l 9 0xe2f81c7593cbaaa9e7492041000) (l 10 0xe6fe32b6781c7593cbaaa492041000))) (n 20 (n 44 (l 9 0x81cdd2bcde08aaa9e76593cf041) (l 10 0xe6f372b6781cdd2e08aaa6593cf041)) (n 44 (l 10 0x81c759dd2bcd3cbe08aaa9e7041000) (l 11 0xe6f372b6781c759dd23cbe08aaa041000))))))))))) (n 22 (n 11 (l 10 0xe6fae7a24837940d76b32759108c01) (n 44 (n 0 (l 9 0xdf713620c824759141bef9e73cf) (n 4 (l 8 0x96489975480cc01bef9e73cf) (n 32 (n 1 (l 8 0xdb6899754bef9e79653cf208) (n 20 (l 8 0x899c30bef9e79653cf208145) (l 9 0xda265dc30bef9e79653cf208145))) (n 1 (l 9 0xdb6899754964308df7bef9e73cf) (n 20 (l 9 0x964899308df7c30bef9e73cf145) (l 10 0x964da265d308df7c30bef9e73cf145)))))) (n 0 (n 4 (l 8 0xe6fae7a2475980cec1cb23cf) (n 1 (l 9 0xe6fae7a24837759308db6cb23cf) (n 32 (l 9 0xaeb9e8759bcaec8e45db6cb23cf) (l 10 0xef7ae7a2475920cbcae45db6cb23cf)))) (n 4 (n 43 (l 9 0xefb070a2475980ce79d75cb23cf) (n 40 (l 9 0xe79bf5efb07075980ccb29653cf) (l 10 0xefb070e6fd6796489975480ccb23cf))) (n 43 (n 1 (l 8 0xdb5de0928759308e79cb23cf) (n 32 (l 9 0xe45d76759ec8cb2c30a283cf28a) (l 10 0xef7e45d76a2475920ccb2c303cf28a))) (n 1 (l 10 0xd67da2a14759bf9de0925308cb23cf) (n 40 (n 47 (n 8 (l 8 0xde0759db6cb2c309653cf145) (l 9 0xef775980cdb6cb2c309653cf145)) (n 5 (n 8 (l 8 0xde0759db6cb2c309653cf28a) (l 9 0xef775980cdb6cb2c309653cf28a)) (n 8 (l 9 0xdb5de0759e79cb2c309653cf28a) (l 10 0xef7db575980ce79cb2c309653cf28a)))) (n 53 (n 32 (l 9 0x899754ec8e79cb2c309653cf28a) (l 10 0xef796489975420ce79cb2c303cf28a)) (n 32 (n 20 (l 9 0x899bcaec8e45cb2c309e79653cf) (l 10 0xda265dbcaec8e45cb2c309e79653cf)) (n 8 (n 20 (l 9 0x964899bcae45df7cb2c309e73cf) (l 10 0x964da265dbcae45df7cb2c309e73cf)) (n 20 (l 10 0xef7964899bcae45cb2c309e73cf30c) (l 11 0xef7964da265dbcae45cb2c309e73cf30c)))))))))))) (n 43 (n 4 (n 48 (l 9 0xa2481a65d312efb2cfe79d75cb2) (n 32 (l 9 0xe327593cbec1d40e79b6da28492) (l 10 0xe32b6d92875c65a48c2cfec1d40e79))) (n 5 (n 32 (l 9 0xdad759c8dec8c00a284923cf28a) (n 13 (l 9 0xdad75c65add2c00a283cf28a208) (n 45 (n 8 (l 8 0x75c65add2cb2a283cf28a000) (l 9 0xef775c65a48ccb2a283cf28a000)) (n 8 (l 9 0xa2475c65add2c00db6cb23cf28a) (l 10 0xef7a2475c65a48cc00db6cb23cf28a))))) (n 12 (n 48 (l 9 0xef7db5a2475d65ae79cb23cf28a) (l 10 0xef7e32dad92875c65a04ad40e793cf)) (n 36 (l 10 0xdb503071d65add204a2cfec8e79cb2) (n 48 (l 10 0xdb581a65ddd2c8d3cf2caec8e79a28) (n 59 (n 25 (l 9 0xe32dad81cd40e79a284923cf28a) (l 10 0xe32dad75c81ad40e79a284923cf28a)) (n 32 (l 10 0xdad759c8d3cbe08281d40e79a28492) (l 11 0xdad75c65add2c8d3cbe08281d40e79a28)))))))) (n 11 (n 36 (l 10 0xcace6fdb6d6701775c65add2108c01) (n 48 (n 4 (l 9 0x820699757e79bf59e8b32965492) (n 44 (l 9 0x820699757dd2bcddb69e7965208) (l 10 0x820699757e6fd763729e8dd2965208))) (n 53 (n 32 (n 4 (l 8 0xe32759e79b6da28965492041) (l 9 0x759c8de08e79b6da28965492041)) (n 4 (l 9 0xe3295c699757e79b6da28492041) (l 10 0x95c699757dd2c8de08e79b6da28041))) (n 4 (n 44 (l 9 0x81c699757940e2faaa9e7492041) (n 23 (l 9 0xe6fe32b6d9e895c699aaa492041) (n 28 (l 9 0xe6fe32b6d9e8699aaa492041000) (l 10 0xe6fe32b6d9e881a65d940aaa492041)))) (n 32 (n 44 (l 9 0x759bcde08940db6aaa9e7492041) (l 10 0xe6f372dad9e8759e08940aaa492041)) (n 44 (n 29 (l 9 0xdd2bcde08940db6aaa9e769a041) (l 10 0x95c699017dd2bcde08db6aaa9e7041)) (n 29 (l 10 0xe6f372dad9e8dd2e08940aaa69a041) (l 11 0xe6f372dad9e895c699017dd2e08aaa041)))))))) (n 36 (n 53 (n 29 (n 1 (l 8 0xdf748c204e79cb28a269a3cf) (n 4 (l 8 0x48cefbe79cb2c308a269a3cf) (n 8 (l 8 0xdd2e79cb2c308a269a3cf28a) (l 9 0xef748ce79cb2c308a269a3cf28a)))) (n 1 (n 4 (l 8 0x71c89969448ce79cb25d73cf) (l 9 0x71c899694dd2308e79cb25d73cf)) (n 4 (l 9 0xc1c89969448cefbe79cb25d73cf) (n 8 (l 9 0xc1c899694dd2e79cb25d73cf28a) (l 10 0xef7c1c89969448ce79cb25d73cf28a))))) (n 4 (n 0 (l 8 0xcace6f75c65a48cec19e73cf) (l 10 0xcace6fec1c1c89969475748c9e73cf)) (n 0 (n 44 (l 9 0x75c65add2308141db6bef9e73cf) (n 1 (l 9 0xe6f75c65add2308db6cb29e73cf) (n 8 (l 9 0x75c65add2bcae45db6cb29e73cf) (l 10 0xef775c65a48cbcae45db6cb29e73cf)))) (n 1 (l 10 0xcace6fd9469989c757dd23089e73cf) (n 29 (n 44 (l 9 0xda2dd2308c30bef9e769a3cf145) (n 8 (l 9 0xda2dd2bcae45cb2c309e769a3cf) (l 10 0xef7da248cbcae45cb2c309e769a3cf))) (n 44 (n 34 (l 9 0x694dd2308c30bef9e75d73cf145) (l 10 0xc1cd94699dd2308bef9e75d73cf145)) (n 34 (n 8 (l 9 0x694dd2bcae45cb2c309e75d73cf) (l 10 0xef769448cbcae45cb2c309e75d73cf)) (n 8 (l 10 0xc1cd94699dd2bcae45cb29e75d73cf) (l 11 0xef7c1cd9469948cbcae45cb29e75d73cf))))))))) (n 44 (n 0 (n 4 (l 9 0x82071d699e2f312aaa9e73cf041) (n 12 (l 9 0xe2f75c65a141df7db6aaa9e73cf) (n 32 (l 9 0x759bcde08141db6aaa9e74923cf) (l 10 0x75c65add2bcde08141db6aaa9e73cf)))) (n 4 (n 28 (l 9 0xe2f65969448caaa9e75d73cf041) (n 25 (l 9 0xe2f817312aaac019e79655143cf) (n 32 (l 9 0xe2f754aaac019e79658a24923cf) (l 10 0xe2f69475748caaac019e79658a23cf)))) (n 28 (n 12 (l 9 0xe2fd94699141df7aaa9e75d73cf) (l 10 0xd94699dd2bcde08141aaa9e75d73cf)) (n 12 (n 20 (l 9 0xe2f141c2a899df79e79655d73cf) (l 10 0xe2f141c2ada265a757df79e79653cf)) (n 56 (n 20 (l 9 0x899817dd2aaa9e79653cf34d041) (n 25 (l 9 0x817dd2db6aaa9e79653cf34d041) (l 10 0xda275781add2aaa9e79653cf34d041))) (n 20 (l 10 0xc2a899817dd2bcd0459e79653cf208) (n 25 (l 10 0xc2a817dd2bcd045db69e79653cf208) (l 11 0xc2ada275781add2bcd0459e79653cf208)))))))) (n 0 (n 4 (n 32 (l 9 0xe6fe32b6d9e8759ec1aaa4923cf) (l 10 0xe6fe32b6d9e875c65a48cec1aaa3cf)) (n 12 (n 1 (l 9 0xe6fe32dad9e875c65adf7aaa3cf) (l 10 0xef7e45e32dad9e875c65abcaaaa3cf)) (n 47 (n 32 (l 9 0xdad9e8759ec8045cb2aaa4923cf) (l 10 0xdad9e875c65add2ec8045cb2aaa3cf)) (n 59 (n 5 (n 25 (l 8 0xdad9e881ccb2aaa4923cf28a) (l 9 0xdad9e875c81acb2aaa4923cf28a)) (n 25 (l 9 0xe32dad9e881ce79aaa4923cf28a) (l 10 0xe32dad9e875c81ae79aaa4923cf28a))) (n 5 (n 32 (l 9 0xdad9e8759c8daaa4923cf28a208) (l 10 0xdad9e875c65add2c8daaa3cf28a208)) (n 32 (l 10 0xdad9e8759c8de08281e79aaa4923cf) (l 11 0xdad9e875c65add2c8de08281e79aaa3cf))))))) (n 4 (n 28 (l 10 0xe6fe32b67d6aa1469948cec15d73cf) (n 48 (n 20 (l 9 0xe6fd67899817312efbcb29653cf) (n 25 (l 9 0xe79bf59e8817312efbcb29653cf) (l 10 0xe6fd67a2275781a312efbcb29653cf))) (n 20 (l 10 0xe6fe32b67d6a899817312ec19653cf) (n 25 (l 10 0xe6fe32d6ab6d9e8817312ec19653cf) (l 11 0xe6fe32b67d6aa2275781a312ec19653cf))))) (n 28 (n 47 (n 20 (n 59 (l 8 0xb6748ccb2aaa6595d73cf145) (l 9 0xb67dd2308141cb2aaa6595d73cf)) (n 59 (l 9 0xdad9e869948ccb2aaa5d73cf145) (l 10 0xdad9e8699dd2308141cb2aaa5d73cf))) (n 5 (n 12 (n 20 (l 8 0xef7b67cb2aaa6595d73cf28a) (l 9 0xef7dad9e8699cb2aaa5d73cf28a)) (n 20 (l 9 0xb67dd2c8dec8aaa6595d73cf28a) (l 10 0xdad9e8699dd2c8dec8aaa5d73cf28a))) (n 59 (n 20 (l 9 0xe32b67d6a48ce796595d73cf28a) (l 10 0xe32dadd6a9e869948ce795d73cf28a)) (n 12 (n 20 (l 9 0xe32b67d6a281e79df76595d73cf) (l 10 0xe32dadd6a9e8699281e79df75d73cf)) (n 20 (l 10 0xb67d6add2c8de08281e796595d73cf) (l 11 0xdadd6a9e8699dd2c8de08281e795d73cf)))))) (n 47 (n 20 (n 1 (l 9 0xb67899817dd2308cb2aaa9653cf) (n 12 (l 9 0xef7c2ab67899cb29655d73cf145) (l 10 0xc2ab67899817dd2ec8cb29653cf145))) (n 32 (n 1 (n 34 (l 8 0xb67cb2aaa96575d4923cf208) (l 9 0xdad9e8759cb2aaa9654923cf208)) (n 34 (l 9 0xc2ab67ec8cb296575d4923cf145) (l 10 0xdadc2a9e8759ec8cb29654923cf145))) (n 1 (n 25 (l 9 0xdad9e8dd2308cb2aaa9655d73cf) (n 12 (n 34 (l 8 0xb67757df7cb2aaa96569a3cf) (l 9 0xdad9e8757df7cb2aaa96569a3cf)) (n 34 (l 9 0xb67757dd2cb2aaa96569a3cf208) (l 10 0xdad9e8757dd2cb2aaa96569a3cf208)))) (n 25 (n 45 (n 8 (l 8 0xdd2cb2aaaa289655d73cf145) (l 9 0xef748ccb2aaaa289655d73cf145)) (n 8 (l 9 0xc2aa27dd2db6cb29655d73cf145) (l 10 0xef7c2aa2748cdb6cb29655d73cf145))) (n 45 (n 8 (l 9 0xa22757dd2cb2aaa96569a3cf145) (l 10 0xef7a2275748ccb2aaa96569a3cf145)) (n 8 (l 10 0xc2ada2a27757dd2cb296569a3cf145) (l 11 0xef7c2ada2a2775748ccb296569a3cf145))))))) (n 1 (n 12 (n 20 (l 9 0xe32b67d6a899e79df79655d73cf) (n 25 (l 9 0xe32dadd6a9e8e79df79655d73cf) (n 39 (l 9 0xe32da2757e79df7aaa96569a3cf) (l 10 0xe32dadd6a8a8757e79df796569a3cf)))) (n 20 (l 10 0xb67d6a899817dd2c8de08e799653cf) (n 25 (l 10 0xdadd6a9e8817dd2c8de08e799653cf) (n 32 (n 39 (l 9 0xda2c8de08e79aaa96575d4923cf) (l 10 0xdadd6a8a8c8de08e7996575d4923cf)) (n 39 (l 10 0xda2757dd2c8de08e79aaa96569a3cf) (l 11 0xdadd6a8a8757dd2c8de08e7996569a3cf)))))) (n 12 (n 20 (n 5 (l 9 0xef7c2ab67899cb29655d73cf28a) (n 48 (l 9 0xef7d67899e79cb29655d73cf28a) (l 10 0xef7e32b67d6a899e799655d73cf28a))) (n 53 (l 10 0xef7e32c2da2265a757e799653cf28a) (n 25 (l 10 0xef7e45e32dadc2a9e89655d73cf28a) (n 45 (l 10 0xef7e45e32a22757aaa96569a3cf28a) (l 11 0xef7e45e32c2ada2a2775796569a3cf28a))))) (n 20 (n 56 (l 10 0xb67d6a899817dd2ecde799653cf28a) (n 53 (l 10 0xc2d899817dd2c8dec8e799653cf28a) (l 11 0xc2ab67899817dd2c8dec8e459653cf28a))) (n 53 (n 25 (n 55 (l 9 0xc2dc8de08e79a289655d73cf28a) (n 56 (l 9 0x817ecde79b6da289654923cf28a) (l 10 0xc2d817c8dec8e79a289654923cf28a))) (n 32 (n 56 (l 9 0xa22ecde79b6d96575d4923cf28a) (l 10 0xc2da22c8dec8e7996575d4923cf28a)) (n 56 (l 10 0xa22757dd2ecde79b6d96569a3cf28a) (l 11 0xc2da22757dd2c8dec8e7996569a3cf28a)))) (n 56 (n 25 (l 10 0xdad9e8817dd2ecde79aaa9653cf28a) (n 32 (n 34 (l 9 0xb67ecde79aaa96575d4923cf28a) (l 10 0xdad9e8ecde79aaa96575d4923cf28a)) (n 34 (l 10 0xb67757dd2ecde79aaa96569a3cf28a) (l 11 0xdad9e8757dd2ecde79aaa96569a3cf28a)))) (n 25 (l 11 0xdadc2a9e8817dd2c8dec8e459653cf28a) (n 32 (n 45 (l 10 0xa22c8dec8e45aaa96575d4923cf28a) (l 11 0xc2ada2a27c8dec8e4596575d4923cf28a)) (n 45 (l 11 0xa22757dd2c8dec8e45aaa96569a3cf28a) (l 12 0xc2ada2a27757dd2c8dec8e4596569a3cf28a)))))))))))))))))))

private theorem c113 : P 857299891164331323 13 := chk_P d113 857299891164331323 13 (by decide +kernel)

private theorem c111 : P 857299891298549051 13 :=
  P_step 857299891298549051 27 12 279572432402038059 857299891164331323 (by decide +kernel) (by decide +kernel) c112 c113

private theorem c109 : P 1145530267450260795 13 :=
  P_step 1145530267450260795 58 12 587078965552002362 857299891298549051 (by decide +kernel) (by decide +kernel) c110 c111

private theorem c107 : P 1147782067263946043 13 :=
  P_step 1147782067263946043 51 12 1108195250583944210 1145530267450260795 (by decide +kernel) (by decide +kernel) c108 c109

private theorem c105 : P 1147852436008123707 13 :=
  P_step 1147852436008123707 46 12 1110445813405101371 1147782067263946043 (by decide +kernel) (by decide +kernel) c106 c107

private theorem c103 : P 1147854635031379259 13 :=
  P_step 1147854635031379259 41 12 570084222645091627 1147852436008123707 (by decide +kernel) (by decide +kernel) c104 c105

private theorem c101 : P 1147854635031510331 13 :=
  P_step 1147854635031510331 17 12 1129557524518835259 1147854635031379259 (by decide +kernel) (by decide +kernel) c102 c103

private theorem c99 : P 1147854635031510335 13 :=
  P_step 1147854635031510335 2 12 984317055049577531 1147854635031510331 (by decide +kernel) (by decide +kernel) c100 c101

private theorem c97 : P 1147854669391248703 13 :=
  P_step 1147854669391248703 35 12 1111805410544069949 1147854635031510335 (by decide +kernel) (by decide +kernel) c98 c99

private theorem c95 : P 1147854677981183295 13 :=
  P_step 1147854677981183295 33 12 931676779890252095 1147854669391248703 (by decide +kernel) (by decide +kernel) c96 c97

private theorem c93 : P 1147854677981199679 13 :=
  P_step 1147854677981199679 14 12 859342689404065823 1147854677981183295 (by decide +kernel) (by decide +kernel) c94 c95

private theorem c91 : P 1147854677981199807 13 :=
  P_step 1147854677981199807 7 12 957542409050715189 1147854677981199679 (by decide +kernel) (by decide +kernel) c92 c93

private theorem c89 : P 1152358277608570303 13 :=
  P_step 1152358277608570303 52 12 920343727129656749 1147854677981199807 (by decide +kernel) (by decide +kernel) c90 c91

private theorem c87 : P 1152921227561991615 13 :=
  P_step 1152921227561991615 49 12 962036112771411389 1152358277608570303 (by decide +kernel) (by decide +kernel) c88 c89

private theorem c85 : P 1152921502439898559 13 :=
  P_step 1152921502439898559 38 12 1152757790634311085 1152921227561991615 (by decide +kernel) (by decide +kernel) c86 c87

private theorem c79 : P 1152921504587382207 13 :=
  P_step 1152921504587382207 31 12 1134624352102710431 1152921502439898559 (by decide +kernel) (by decide +kernel) c80 c85

private theorem c69 : P 1152921504604159423 13 :=
  P_step 1152921504604159423 24 12 1152763164937584045 1152921504587382207 (by decide +kernel) (by decide +kernel) c70 c79

private theorem c61 : P 1152921504606256575 13 :=
  P_step 1152921504606256575 21 12 1116872915128970685 1152921504604159423 (by decide +kernel) (by decide +kernel) c62 c69

private theorem c49 : P 1152921504606780863 13 :=
  P_step 1152921504606780863 19 12 936743774378416575 1152921504606256575 (by decide +kernel) (by decide +kernel) c50 c61

private theorem c37 : P 1152921504606846399 13 :=
  P_step 1152921504606846399 16 12 431219045806401983 1152921504606780863 (by decide +kernel) (by decide +kernel) c38 c49

private theorem c21 : P 1152921504606846911 13 :=
  P_step 1152921504606846911 9 12 1152842334937503894 1152921504606846399 (by decide +kernel) (by decide +kernel) c22 c37

private theorem c1 : P 1152921504606846975 13 :=
  P_step 1152921504606846975 6 12 558436457585273630 1152921504606846911 (by decide +kernel) (by decide +kernel) c2 c21

private theorem P_root : P 1152921504606846975 13 := c1

private theorem full : ∀ x : Fin 60, Nat.testBit 1152921504606846975 x.val = true := by decide +kernel

private theorem indep_lt (s : Finset (Fin 60)) (h : G.IsIndepSet (s : Set (Fin 60))) : s.card < 13 :=
  P_root s (fun x _ => full x) h

private theorem rows_disjoint : ∀ a b : Fin 60, t a b = true → R a.val &&& R b.val = 0 := by
  decide +kernel

private theorem cliqueFree : G.CliqueFree 3 := by
  have key : ∀ a b c : Fin 60, t a b = true → t a c = true → t b c = true → False := by
    intro a b c hab hac hbc
    have h := congrArg (fun x => x.testBit c.val) (rows_disjoint a b hab)
    simp only [Nat.testBit_and, R_adj, hac, hbc, Nat.zero_testBit] at h
    simp at h
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  exact key a b c hab hac hbc

private theorem H_le_of_le_60 {n : ℕ} (hn : n ≤ 60) : Erdos151.H n ≤ 12 := by
  let e : Fin n ↪ Fin 60 := Fin.castLEEmb hn
  let Gn : SimpleGraph (Fin n) := G.comap e
  have hcf : Gn.CliqueFree 3 := cliqueFree.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩
  unfold Erdos151.H
  apply csSup_le'
  intro k hk
  by_contra hk12
  push_neg at hk12
  obtain ⟨s, hs⟩ := hk Gn hcf
  obtain ⟨u, hus, huc⟩ :=
    Finset.exists_subset_card_eq (show 13 ≤ s.card by rw [hs.card_eq]; omega)
  have hind : G.IsIndepSet ((u.map e : Finset (Fin 60)) : Set (Fin 60)) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    exact hs.isIndepSet (hus ha) (hus hb) hab hadj
  have := indep_lt _ hind
  rw [Finset.card_map] at this
  omega

end R313

private lemma no_triangle_adj {V : Type*} {L : SimpleGraph V} (htf : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hac : L.Adj a c) (hbc : L.Adj b c) : False :=
  htf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma del1_of_subset_zero_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (A : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y)
    (hB : ∃ a b : V, ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab⟩ := hB
  refine ⟨fun x => decide (x ∈ A), a, b, ?_⟩
  intro x y hxy hEq
  by_cases hx : x ∈ A
  · have hy : y ∈ A := by
      by_contra hny
      simp [hx, hny] at hEq
    exact (hA x hx y hy hxy).elim
  · have hy : y ∉ A := by
      intro hy
      simp [hx, hy] at hEq
    exact hab x hx y hy hxy

private lemma del1_of_subset_one_zero {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (A : Finset V)
    (hA : ∃ a b : V, ∀ x ∈ A, ∀ y ∈ A, L.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hB : ∀ x ∉ A, ∀ y ∉ A, ¬ L.Adj x y) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab⟩ := hA
  refine ⟨fun x => decide (x ∈ A), a, b, ?_⟩
  intro x y hxy hEq
  by_cases hx : x ∈ A
  · have hy : y ∈ A := by
      by_contra hny
      simp [hx, hny] at hEq
    exact hab x hx y hy hxy
  · have hy : y ∉ A := by
      intro hy
      simp [hx, hy] at hEq
    exact (hB x hx y hy hxy).elim

private lemma exists_adj_deg_le_one_erase {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (v : V) (hv : L.degree v ≤ 1)
    (hsub : ∃ (side : {x : V // x ≠ v} → Bool) (a b : {x : V // x ≠ v}),
      ∀ x y, L.Adj x.val y.val → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨side₀, a, b, hab⟩ := hsub
  let side (x : V) : Bool :=
    if hx : x = v then
      if hu : ∃ u : {y : V // y ≠ v}, L.Adj v u.val then !side₀ hu.choose else false
    else side₀ ⟨x, hx⟩
  refine ⟨side, a.val, b.val, ?_⟩
  intro x y hxy hEq
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := hxy.ne.symm
    have hex : ∃ u : {z : V // z ≠ x}, L.Adj x u.val := ⟨⟨y, hyv⟩, hxy⟩
    have huniq : hex.choose = ⟨y, hyv⟩ := by
      have h1 : hex.choose.val ∈ L.neighborFinset x := (L.mem_neighborFinset x _).mpr hex.choose_spec
      have h2 : y ∈ L.neighborFinset x := (L.mem_neighborFinset x y).mpr hxy
      have hle : (L.neighborFinset x).card ≤ 1 := by rwa [L.card_neighborFinset_eq_degree]
      exact Subtype.ext (card_le_one_iff.mp hle h1 h2)
    have hEq' : (!side₀ hex.choose) = side₀ ⟨y, hyv⟩ := by
      simpa [side, hex, hyv] using hEq
    rw [huniq] at hEq'
    cases h : side₀ ⟨y, hyv⟩ <;> simp [h] at hEq'
  · by_cases hyv : y = v
    · subst hyv
      have hex : ∃ u : {z : V // z ≠ y}, L.Adj y u.val := ⟨⟨x, hxv⟩, hxy.symm⟩
      have huniq : hex.choose = ⟨x, hxv⟩ := by
        have h1 : hex.choose.val ∈ L.neighborFinset y := (L.mem_neighborFinset y _).mpr hex.choose_spec
        have h2 : x ∈ L.neighborFinset y := (L.mem_neighborFinset y x).mpr hxy.symm
        have hle : (L.neighborFinset y).card ≤ 1 := by rwa [L.card_neighborFinset_eq_degree]
        exact Subtype.ext (card_le_one_iff.mp hle h1 h2)
      have hEq' : side₀ ⟨x, hxv⟩ = !side₀ hex.choose := by
        simpa [side, hex, hxv] using hEq
      rw [huniq] at hEq'
      cases h : side₀ ⟨x, hxv⟩ <;> simp [h] at hEq'
    · have hEq' : side₀ ⟨x, hxv⟩ = side₀ ⟨y, hyv⟩ := by
        simpa [side, hxv, hyv] using hEq
      rcases hab ⟨x, hxv⟩ ⟨y, hyv⟩ hxy hEq' with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩
      · exact Or.inr ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩

/-- A triangle-free 2-regular graph on at most 4 vertices is bipartite (in fact `C_4` or empty). -/
private lemma two_reg_le_four_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (h2 : ∀ v : V, L.degree v = 2) (hcard : Fintype.card V ≤ 4) :
    ∃ side : V → Bool, ∀ x y, L.Adj x y → side x ≠ side y := by
  by_cases hne : Nonempty V
  · obtain ⟨v0⟩ := hne
    let A := L.neighborFinset v0
    have hAcard : A.card = 2 := by rw [L.card_neighborFinset_eq_degree, h2 v0]
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
      no_triangle_adj htf ((L.mem_neighborFinset v0 x).mp hx) ((L.mem_neighborFinset v0 y).mp hy) hxy
    have hBcard : (Aᶜ.erase v0).card ≤ 1 := by
      have hv0 : v0 ∈ Aᶜ := by simp [A]
      have h1 : Aᶜ.card = Fintype.card V - 2 := by rw [card_compl, hAcard]
      have h2' := card_erase_add_one hv0
      omega
    refine ⟨fun x => decide (x ∈ A), ?_⟩
    intro x y hxy hEq
    by_cases hx : x ∈ A
    · have hy : y ∈ A := by by_contra hny; simp [hx, hny] at hEq
      exact hAind x hx y hy hxy
    · have hy : y ∉ A := by intro hy; simp [hx, hy] at hEq
      have hxv : x ≠ v0 := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
      have hyv : y ≠ v0 := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
      have hx' : x ∈ Aᶜ.erase v0 := mem_erase.mpr ⟨hxv, mem_compl.mpr hx⟩
      have hy' : y ∈ Aᶜ.erase v0 := mem_erase.mpr ⟨hyv, mem_compl.mpr hy⟩
      exact hxy.ne (card_le_one_iff.mp hBcard hx' hy')
  · exact ⟨fun _ => false, fun x => (hne ⟨x⟩).elim⟩

/-- In a 2-regular finite triangle-free graph, a cycle starting from any vertex has length ≥ 4
and is disconnected from the remaining vertices. -/
private lemma two_reg_cycle_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (h2 : ∀ v : V, L.degree v = 2) (v0 : V) :
    ∃ (m : ℕ) (f : Fin m → V),
      4 ≤ m ∧ Function.Injective f ∧
      (∀ i j : Fin m, L.Adj (f i) (f j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
      (∀ i : Fin m, ∀ y : V, L.Adj (f i) y → ∃ j : Fin m, f j = y) := by
  -- Follow the unique next neighbor from v0
  have hex0 : (L.neighborFinset v0).Nonempty := card_pos.mp (by rw [L.card_neighborFinset_eq_degree, h2 v0]; omega)
  let v1 := hex0.choose
  have hv01 : L.Adj v0 v1 := (L.mem_neighborFinset v0 v1).mp hex0.choose_spec
  have hnext : ∀ prev cur : V, L.Adj prev cur → ∃ nxt : V, L.Adj cur nxt ∧ nxt ≠ prev := by
    intro prev cur hpc
    have hcard : ((L.neighborFinset cur).erase prev).card = 1 := by
      have hmem : prev ∈ L.neighborFinset cur := (L.mem_neighborFinset cur prev).mpr hpc.symm
      have h1 := card_erase_add_one hmem
      rw [L.card_neighborFinset_eq_degree, h2 cur] at h1
      omega
    obtain ⟨nxt, hnxt⟩ := card_pos.mp (by omega : 0 < ((L.neighborFinset cur).erase prev).card)
    exact ⟨nxt, (L.mem_neighborFinset cur nxt).mp (mem_erase.mp hnxt).2, (mem_erase.mp hnxt).1⟩
  have huniq : ∀ prev cur x y : V, L.Adj prev cur → L.Adj cur x → x ≠ prev →
      L.Adj cur y → y ≠ prev → x = y := by
    intro prev cur x y hpc hcx hxp hcy hyp
    have hcard : ((L.neighborFinset cur).erase prev).card = 1 := by
      have hmem : prev ∈ L.neighborFinset cur := (L.mem_neighborFinset cur prev).mpr hpc.symm
      have h1 := card_erase_add_one hmem
      rw [L.card_neighborFinset_eq_degree, h2 cur] at h1
      omega
    exact card_le_one_iff.mp (by rw [hcard])
      (mem_erase.mpr ⟨hxp, (L.mem_neighborFinset cur x).mpr hcx⟩)
      (mem_erase.mpr ⟨hyp, (L.mem_neighborFinset cur y).mpr hcy⟩)
  -- Build infinite sequence of pairs (cur, prev) with L.Adj prev cur
  let step : {p : V × V // L.Adj p.2 p.1} → {p : V × V // L.Adj p.2 p.1} := fun p =>
    ⟨((hnext p.1.2 p.1.1 p.2).choose, p.1.1), (hnext p.1.2 p.1.1 p.2).choose_spec.1⟩
  let seq : ℕ → {p : V × V // L.Adj p.2 p.1} := fun k => step^[k] ⟨(v1, v0), hv01⟩
  let vert : ℕ → V := fun k => if k = 0 then v0 else (seq (k - 1)).1.1
  have hvert_adj : ∀ k : ℕ, L.Adj (vert k) (vert (k + 1)) := by
    intro k
    cases k with
    | zero => simpa [vert, seq] using hv01
    | succ k =>
      have hs : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      simpa [vert, hs, step] using (hnext (seq k).1.2 (seq k).1.1 (seq k).2).choose_spec.1
  have hvert_ne2 : ∀ k : ℕ, vert (k + 2) ≠ vert k := by
    intro k
    cases k with
    | zero =>
      have hs : seq 1 = step (seq 0) := Function.iterate_succ_apply' step 0 _
      simpa [vert, hs, step, seq] using (hnext v0 v1 hv01).choose_spec.2
    | succ k =>
      have hs1 : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
      have hs2 : seq (k + 2) = step (seq (k + 1)) := Function.iterate_succ_apply' step (k + 1) _
      have hprev : (seq (k + 1)).1.2 = vert (k + 1) := by simp [vert, hs1, step]
      have hne := (hnext (seq (k + 1)).1.2 (seq (k + 1)).1.1 (seq (k + 1)).2).choose_spec.2
      simpa [vert, hs2, step, hprev] using hne
  -- Since V is finite, vert must repeat: find least m > 0 such that vert m = v0 (or first repeat)
  have hrep : ∃ a b : ℕ, a < b ∧ vert a = vert b := by
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite vert
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  -- Let b0 be minimal with ∃ a < b0, vert a = vert b0
  have hex_b : ∃ b : ℕ, ∃ a < b, vert a = vert b := ⟨hrep.choose_spec.choose, hrep.choose, hrep.choose_spec.choose_spec⟩
  let m := Nat.find hex_b
  have hm_spec : ∃ a < m, vert a = vert m := Nat.find_spec hex_b
  obtain ⟨a0, ha0m, heq0⟩ := hm_spec
  have hmin : ∀ i j : ℕ, i < j → j < m → vert i ≠ vert j := fun i j hij hjm h =>
    Nat.find_min hex_b hjm ⟨i, hij, h⟩
  -- Must have a0 = 0! Otherwise vert (a0 - 1), vert (a0 + 1), vert (m - 1) are 3 distinct neighbors of vert a0!
  have ha0_zero : a0 = 0 := by
    by_contra hnz
    have ha0_pos : 0 < a0 := Nat.pos_of_ne_zero hnz
    have hm_ge2 : 2 ≤ m := by omega
    have h1 : L.Adj (vert a0) (vert (a0 - 1)) := by
      have := hvert_adj (a0 - 1)
      rw [Nat.sub_add_cancel ha0_pos] at this
      exact this.symm
    have h2' : L.Adj (vert a0) (vert (a0 + 1)) := hvert_adj a0
    have h3 : L.Adj (vert a0) (vert (m - 1)) := by
      rw [heq0]
      have := hvert_adj (m - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    have hne12 : vert (a0 - 1) ≠ vert (a0 + 1) := by
      have := hvert_ne2 (a0 - 1)
      rw [show a0 - 1 + 2 = a0 + 1 by omega] at this
      exact this.symm
    have hne13 : vert (a0 - 1) ≠ vert (m - 1) := hmin (a0 - 1) (m - 1) (by omega) (by omega)
    have hne23 : vert (a0 + 1) ≠ vert (m - 1) := by
      by_cases hlt : a0 + 1 < m - 1
      · exact hmin (a0 + 1) (m - 1) hlt (by omega)
      · -- a0 + 1 >= m - 1 means m - a0 <= 2
        have hgap : m = a0 + 1 ∨ m = a0 + 2 := by omega
        rcases hgap with hm1 | hm2
        · rw [hm1] at heq0; exact (L.irrefl (heq0 ▸ hvert_adj a0)).elim
        · rw [hm2] at heq0; exact (hvert_ne2 a0 heq0.symm).elim
    have hsub : ({vert (a0 - 1), vert (a0 + 1), vert (m - 1)} : Finset V) ⊆ L.neighborFinset (vert a0) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (L.mem_neighborFinset _ _).mpr ‹_›
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23,
      L.card_neighborFinset_eq_degree, h2] at hc
    omega
  subst ha0_zero
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with hm1 | hm2 | hm3
    · rw [hm1] at heq0; exact L.irrefl (heq0 ▸ hvert_adj 0)
    · rw [hm2] at heq0; exact hvert_ne2 0 heq0.symm
    · rw [hm3] at heq0; exact no_triangle_adj htf (hvert_adj 0) (heq0 ▸ (hvert_adj 2).symm) (hvert_adj 1)
  let f : Fin m → V := fun i => vert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hmin i.val j.val h j.isLt hij
    · exact hmin j.val i.val h i.isLt hij.symm
  have hcyc : ∀ i : Fin m, L.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 = m
    · have hmod : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      have h1 := hvert_adj i.val
      rw [hlast, ← heq0] at h1
      simpa [f, hmod] using h1
    · have hlt : i.val + 1 < m := by omega
      have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [f, hmod] using hvert_adj i.val
  have hprev_cyc : ∀ i : Fin m,
      L.Adj (f i) (f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj : (j.val + 1) % m = i.val := by
      dsimp [j]
      by_cases hi : i.val = 0
      · rw [hi]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)]
      · have h1 : (i.val + m - 1) % m = i.val - 1 := by
          rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.mod_eq_of_lt i.isLt]
    have := (hcyc j).symm
    simpa [Fin.ext_iff, hj] using this
  have hne_nb : ∀ i : Fin m,
      (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
      ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    by_cases hi : i.val = 0
    · rw [hi] at hv
      have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv
      omega
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv; omega
  have hall_nb : ∀ i : Fin m, ∀ y : V, L.Adj (f i) y →
      y = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      y = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i y hy
    let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hsub : ({f j1, f j2} : Finset V) ⊆ L.neighborFinset (f i) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (L.mem_neighborFinset _ _).mpr (hcyc i)
      · rw [mem_singleton.mp hz]; exact (L.mem_neighborFinset _ _).mpr (hprev_cyc i)
    have hEq := eq_of_subset_of_card_le hsub (by
      rw [card_pair (hinj.ne (hne_nb i)), L.card_neighborFinset_eq_degree, h2])
    have hyM : y ∈ ({f j1, f j2} : Finset V) := by
      rw [hEq]; exact (L.mem_neighborFinset _ _).mpr hy
    rcases mem_insert.mp hyM with rfl | hyM
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton.mp hyM)
  refine ⟨m, f, hm4, hinj, ?_, ?_⟩
  · intro i j
    constructor
    · intro hij
      rcases hall_nb i (f j) hij with h1 | h2'
      · left; exact (congrArg Fin.val (hinj h1)).symm
      · right
        have hjeq := congrArg Fin.val (hinj h2')
        dsimp at hjeq
        rw [hjeq]
        by_cases hi : i.val = 0
        · rw [hi]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel (by omega : 1 ≤ m)]
        · have h1 : (i.val + m - 1) % m = i.val - 1 := by
            rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.mod_eq_of_lt i.isLt]
    · rintro (h | h)
      · have hj : j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [hj]; exact hcyc i
      · have hi : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
        rw [hi]; exact (hcyc j).symm
  · intro i y hy
    rcases hall_nb i y hy with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- Any triangle-free graph on at most 9 vertices with maximum degree at most 2 becomes
bipartite after deleting at most one edge. -/
private theorem tf_max_deg_two_le_nine {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (hcard : Fintype.card V ≤ 9) (hΔ : ∀ v : V, L.degree v ≤ 2) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h k ih =>
    by_cases hlow : ∃ v : V, L.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      by_cases h1 : k ≤ 1
      · refine ⟨fun _ => false, v, v, fun x y hxy _ => ?_⟩
        have hx : x = y := Fintype.card_le_one_iff.mp (by omega) x y
        exact (L.irrefl (hx ▸ hxy)).elim
      · let W := {x : V // x ≠ v}
        let Lw : SimpleGraph W := L.induce {x : V | x ≠ v}
        have hWcard : Fintype.card W = k - 1 := by
          have h := Fintype.card_subtype_compl (fun x : V => x = v)
          simp only [Fintype.card_unique, hn] at h
          exact h
        have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have hWtf : Lw.CliqueFree 3 := by
          intro t ht
          obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
          exact no_triangle_adj htf hab hac hbc
        have hWΔ : ∀ w : W, Lw.degree w ≤ 2 := by
          intro w
          have hsub : (Lw.neighborFinset w).map (Function.Embedding.subtype _) ⊆ L.neighborFinset w.val := by
            intro z hz
            obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
            exact (L.mem_neighborFinset _ _).mpr ((Lw.mem_neighborFinset _ _).mp hu)
          have hc := card_le_card hsub
          rw [card_map, Lw.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at hc
          exact hc.trans (hΔ w.val)
        have hsub := ih (k - 1) (by omega) Lw hWtf (by omega) hWΔ hWne hWcard
        exact exists_adj_deg_le_one_erase L v hv hsub
    · push Not at hlow
      have h2 : ∀ v : V, L.degree v = 2 := fun v => le_antisymm (hΔ v) (by have := hlow v; omega)
      obtain ⟨v0⟩ := hne
      obtain ⟨m, f, hm4, hinj, hadj, hclosed⟩ := two_reg_cycle_decomp L htf h2 v0
      let C : Finset V := univ.image f
      have hCcard : C.card = m := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hnoCross : ∀ x ∈ C, ∀ y ∉ C, ¬ L.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        obtain ⟨j, rfl⟩ := hclosed i y hxy
        exact hy (mem_image_of_mem f (mem_univ j))
      let R := {x : V // x ∉ C}
      let Lr : SimpleGraph R := L.induce {x : V | x ∉ C}
      have hRcard : Fintype.card R = k - m := by
        have h := Fintype.card_subtype_compl (fun x : V => x ∈ C)
        simp only [Fintype.card_coe, hCcard, hn] at h
        exact h
      have hRtf : Lr.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
        exact no_triangle_adj htf hab hac hbc
      have hR2 : ∀ r : R, Lr.degree r = 2 := by
        intro r
        have hEq : (Lr.neighborFinset r).map (Function.Embedding.subtype _) = L.neighborFinset r.val := by
          ext z
          simp only [mem_map, Function.Embedding.coe_subtype, Lr.mem_neighborFinset, L.mem_neighborFinset]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hz
            have hzC : z ∉ C := fun hzc => hnoCross z hzc r.val r.property hz.symm
            exact ⟨⟨z, hzC⟩, hz, rfl⟩
        have := congrArg Finset.card hEq
        rw [card_map, Lr.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at this
        rw [this, h2]
      have hmk : m ≤ k := by
        have := card_le_univ C
        rw [hCcard, hn] at this
        exact this
      have hpar_step : ∀ (a b : Fin m), (a.val + 1) % m = b.val →
          decide (Even a.val) = decide (Even b.val) → a.val + 1 = m ∧ b.val = 0 ∧ ¬ Even m := by
        intro a b hab hEq
        by_cases hlast : a.val + 1 = m
        · rw [hlast, Nat.mod_self] at hab
          have hb0 : b.val = 0 := hab.symm
          have hbE : Even b.val := hb0 ▸ Even.zero
          have haE : Even a.val := by
            have : decide (Even a.val) = true := hEq.trans (decide_eq_true hbE)
            exact of_decide_eq_true this
          refine ⟨hlast, hb0, fun ⟨t, ht⟩ => ?_⟩
          obtain ⟨s, hs⟩ := haE
          omega
        · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < m)] at hab
          exfalso
          have hiff : Even b.val ↔ ¬ Even a.val := by rw [← hab, Nat.even_add_one]
          by_cases haE : Even a.val
          · have hbN : ¬ Even b.val := fun hb => (hiff.mp hb) haE
            rw [decide_eq_true haE, decide_eq_false hbN] at hEq
            cases hEq
          · have hbE : Even b.val := hiff.mpr haE
            rw [decide_eq_false haE, decide_eq_true hbE] at hEq
            cases hEq
      by_cases hmEven : Even m
      · by_cases hRne : Nonempty R
        · obtain ⟨sideR, aR, bR, hRok⟩ := ih (k - m) (by omega) Lr hRtf (by omega) (fun r => (hR2 r).le) hRne hRcard
          let side (x : V) : Bool :=
            if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else sideR ⟨x, hx⟩
          refine ⟨side, aR.val, bR.val, ?_⟩
          intro x y hxy hEq
          by_cases hx : x ∈ C
          · have hy : y ∈ C := by by_contra hny; exact hnoCross x hx y hny hxy
            let ix := (mem_image.mp hx).choose
            let iy := (mem_image.mp hy).choose
            have hix : f ix = x := (mem_image.mp hx).choose_spec.2
            have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
            have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
            have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
              simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
            rcases (hadj ix iy).mp hadj' with h1 | h2'
            · exact ((hpar_step ix iy h1 hEq').2.2 hmEven).elim
            · exact ((hpar_step iy ix h2' hEq'.symm).2.2 hmEven).elim
          · have hy : y ∉ C := fun hyC => hnoCross y hyC x hx hxy.symm
            have hEq' : sideR ⟨x, hx⟩ = sideR ⟨y, hy⟩ := by
              simpa only [side, dif_neg hx, dif_neg hy] using hEq
            rcases hRok ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq' with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2'⟩
        · let side (x : V) : Bool :=
            if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else false
          refine ⟨side, v0, v0, ?_⟩
          intro x y hxy hEq
          have hx : x ∈ C := by by_contra hnx; exact hRne ⟨⟨x, hnx⟩⟩
          have hy : y ∈ C := by by_contra hny; exact hRne ⟨⟨y, hny⟩⟩
          let ix := (mem_image.mp hx).choose
          let iy := (mem_image.mp hy).choose
          have hix : f ix = x := (mem_image.mp hx).choose_spec.2
          have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
          have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
          have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
            simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
          rcases (hadj ix iy).mp hadj' with h1 | h2'
          · exact ((hpar_step ix iy h1 hEq').2.2 hmEven).elim
          · exact ((hpar_step iy ix h2' hEq'.symm).2.2 hmEven).elim
      · have hm5 : 5 ≤ m := by
          by_contra hlt
          have hm4' : m = 4 := by omega
          exact hmEven (hm4' ▸ ⟨2, rfl⟩)
        obtain ⟨sideR, hRbi⟩ := two_reg_le_four_bipartite Lr hRtf hR2 (by omega)
        let side (x : V) : Bool :=
          if hx : x ∈ C then decide (Even (mem_image.mp hx).choose.val) else sideR ⟨x, hx⟩
        let last : Fin m := ⟨m - 1, by omega⟩
        let zero : Fin m := ⟨0, by omega⟩
        refine ⟨side, f last, f zero, ?_⟩
        intro x y hxy hEq
        by_cases hx : x ∈ C
        · have hy : y ∈ C := by by_contra hny; exact hnoCross x hx y hny hxy
          let ix := (mem_image.mp hx).choose
          let iy := (mem_image.mp hy).choose
          have hix : f ix = x := (mem_image.mp hx).choose_spec.2
          have hiy : f iy = y := (mem_image.mp hy).choose_spec.2
          have hadj' : L.Adj (f ix) (f iy) := by rwa [hix, hiy]
          have hEq' : decide (Even ix.val) = decide (Even iy.val) := by
            simpa only [side, dif_pos hx, dif_pos hy, ix, iy] using hEq
          rcases (hadj ix iy).mp hadj' with h1 | h2'
          · obtain ⟨hl, hz, _⟩ := hpar_step ix iy h1 hEq'
            have hixE : ix = last := Fin.ext (by dsimp [last]; omega)
            have hiyE : iy = zero := Fin.ext (by dsimp [zero]; omega)
            exact Or.inl ⟨hix.symm.trans (congrArg f hixE), hiy.symm.trans (congrArg f hiyE)⟩
          · obtain ⟨hl, hz, _⟩ := hpar_step iy ix h2' hEq'.symm
            have hiyE : iy = last := Fin.ext (by dsimp [last]; omega)
            have hixE : ix = zero := Fin.ext (by dsimp [zero]; omega)
            exact Or.inr ⟨hix.symm.trans (congrArg f hixE), hiy.symm.trans (congrArg f hiyE)⟩
        · have hy : y ∉ C := fun hyC => hnoCross y hyC x hx hxy.symm
          have hEq' : sideR ⟨x, hx⟩ = sideR ⟨y, hy⟩ := by
            simpa only [side, dif_neg hx, dif_neg hy] using hEq
          exact (hRbi ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq').elim

/-- Any triangle-free graph on at most 7 vertices becomes bipartite after deleting at most 1 edge. -/
private theorem tf_card_le_seven_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3) (hcard : Fintype.card V ≤ 7) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases h4 : ∃ v : V, 4 ≤ L.degree v
  · obtain ⟨v, hv⟩ := h4
    let A := L.neighborFinset v
    let R := (insert v A)ᶜ
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
      no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
    have hvA : v ∉ A := by simp [A]
    have hRcard : R.card ≤ 2 := by
      change (insert v A)ᶜ.card ≤ 2
      rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree]
      omega
    have hR : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ R ∧ y ∈ R := by
      intro x hx y hy hxy
      have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
      have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
      exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
    apply del1_of_subset_zero_one L A hAind
    by_cases hE : ∃ a ∈ R, ∃ b ∈ R, L.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := hE
      refine ⟨a, b, fun x hx y hy hxy => ?_⟩
      obtain ⟨hxR, hyR⟩ := hR x hx y hy hxy
      have hpair : ({a, b} : Finset V) ⊆ R := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ha
        · rw [mem_singleton.mp hz]; exact hb
      have hEq : ({a, b} : Finset V) = R := eq_of_subset_of_card_le hpair (by rw [card_pair hab.ne]; exact hRcard)
      rw [← hEq] at hxR hyR
      rcases mem_insert.mp hxR with hxEq | hxR <;> rcases mem_insert.mp hyR with hyEq | hyR
      · exact (L.irrefl (hxEq ▸ hyEq ▸ hxy)).elim
      · exact Or.inl ⟨hxEq, mem_singleton.mp hyR⟩
      · exact Or.inr ⟨mem_singleton.mp hxR, hyEq⟩
      · exact (L.irrefl (mem_singleton.mp hxR ▸ mem_singleton.mp hyR ▸ hxy)).elim
    · push Not at hE
      exact ⟨v, v, fun x hx y hy hxy => (hE x (hR x hx y hy hxy).1 y (hR x hx y hy hxy).2 hxy).elim⟩
  · push Not at h4
    by_cases h3 : ∃ v : V, L.degree v = 3
    · obtain ⟨v, hv⟩ := h3
      let A := L.neighborFinset v
      let C := (insert v A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
      have hvA : v ∉ A := by simp [A]
      have hCcard : C.card ≤ 3 := by
        change (insert v A)ᶜ.card ≤ 3
        rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree, hv]
        omega
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      by_cases hmid : ∃ y ∈ C, ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ L.Adj y x ∧ L.Adj y z
      · obtain ⟨y, hyC, x, hxC, z, hzC, hxz, hyx, hyz⟩ := hmid
        have htri : ({x, y, z} : Finset V) = C := by
          have hsub : ({x, y, z} : Finset V) ⊆ C := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (by simp [hyx.ne.symm, hxz]), card_pair hyz.ne]; exact hCcard)
        have hnxz : ¬ L.Adj x z := fun h => no_triangle_adj htf hyx hyz h
        -- Move y into A: y has at most 1 neighbor in A (since deg y <= 3 and x, z in C are neighbors of y)
        have hyA : (A.filter (L.Adj y)).card ≤ 1 := by
          have hsub : insert x (insert z (A.filter (L.Adj y))) ⊆ L.neighborFinset y := by
            intro w hw
            rcases mem_insert.mp hw with rfl | hw
            · exact (L.mem_neighborFinset _ _).mpr hyx
            · rcases mem_insert.mp hw with rfl | hw
              · exact (L.mem_neighborFinset _ _).mpr hyz
              · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
          have hxA : x ∉ A.filter (L.Adj y) := fun h => (mem_compl.mp hxC) (mem_insert_of_mem (mem_filter.mp h).1)
          have hzA : z ∉ A.filter (L.Adj y) := fun h => (mem_compl.mp hzC) (mem_insert_of_mem (mem_filter.mp h).1)
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hxz, hxA]), card_insert_of_notMem hzA,
            L.card_neighborFinset_eq_degree] at hc
          have := h4 y
          omega
        apply del1_of_subset_one_zero L (insert y A)
        · by_cases hnb : ∃ u ∈ A, L.Adj y u
          · obtain ⟨u, huA, hyu⟩ := hnb
            refine ⟨y, u, fun a ha b hb hab => ?_⟩
            rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
            · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
            · subst haEq
              exact Or.inl ⟨rfl, card_le_one_iff.mp hyA (mem_filter.mpr ⟨hb', hab⟩) (mem_filter.mpr ⟨huA, hyu⟩)⟩
            · subst hbEq
              exact Or.inr ⟨card_le_one_iff.mp hyA (mem_filter.mpr ⟨ha', hab.symm⟩) (mem_filter.mpr ⟨huA, hyu⟩), rfl⟩
            · exact (hAind a ha' b hb' hab).elim
          · push Not at hnb
            refine ⟨v, v, fun a ha b hb hab => ?_⟩
            rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
            · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
            · subst haEq; exact (hnb b hb' hab).elim
            · subst hbEq; exact (hnb a ha' hab.symm).elim
            · exact (hAind a ha' b hb' hab).elim
        · intro a ha b hb hab
          have haA : a ∉ A := fun h => ha (mem_insert_of_mem h)
          have hbA : b ∉ A := fun h => hb (mem_insert_of_mem h)
          have hay : a ≠ y := fun h => ha (h ▸ mem_insert_self y A)
          have hby : b ≠ y := fun h => hb (h ▸ mem_insert_self y A)
          obtain ⟨haC, hbC⟩ := hC a haA b hbA hab
          rw [← htri] at haC hbC
          simp only [mem_insert, mem_singleton, hay, hby, false_or] at haC hbC
          rcases haC with rfl | rfl <;> rcases hbC with rfl | rfl
          · exact L.irrefl hab
          · exact hnxz hab
          · exact hnxz hab.symm
          · exact L.irrefl hab
      · push Not at hmid
        -- No vertex in C has 2 neighbors in C; since |C| <= 3, at most 1 edge lies in C!
        apply del1_of_subset_zero_one L A hAind
        by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
        · obtain ⟨a, haC, b, hbC, hab⟩ := hE
          refine ⟨a, b, fun x hx y hy hxy => ?_⟩
          obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · exact Or.inl ⟨rfl, hyb⟩
            · exact (hmid x hxC b hbC y hyC (Ne.symm hyb) hab hxy).elim
          · by_cases hxb : x = b
            · subst hxb
              by_cases hya : y = a
              · exact Or.inr ⟨rfl, hya⟩
              · exact (hmid x hxC a haC y hyC (Ne.symm hya) hab.symm hxy).elim
            · by_cases hya : y = a
              · subst hya
                exact (hmid y hyC b hbC x hxC (Ne.symm hxb) hab hxy.symm).elim
              · by_cases hyb : y = b
                · subst hyb
                  exact (hmid y hyC a haC x hxC (Ne.symm hxa) hab.symm hxy.symm).elim
                · -- x, y, a, b would be 4 distinct elements in C, contradicting |C| <= 3
                  have hsub : ({a, b, x, y} : Finset V) ⊆ C := by
                    intro w hw
                    simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by simp [hab.ne, Ne.symm hxa, Ne.symm hya]),
                    card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]),
                    card_pair hxy.ne] at hc
                  omega
        · push Not at hE
          exact ⟨v, v, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
    · push Not at h3
      exact tf_max_deg_two_le_nine L htf (by omega) (fun v => by have := h4 v; have := h3 v; omega) hne

/-- Any finite triangle-free graph with at most 9 edges (`∑ v, L.degree v ≤ 18`) becomes
bipartite after deleting at most one edge. -/
private theorem tf_le_nine_edges_del1_bip {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) (htf : L.CliqueFree 3)
    (hedges : ∑ v : V, L.degree v ≤ 18) (hne : Nonempty V) :
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h k ih =>
    by_cases h7 : k ≤ 7
    · exact tf_card_le_seven_del1_bip L htf (by omega) hne
    by_cases hlow : ∃ v : V, L.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hlow
      let W := {x : V // x ≠ v}
      let Lw : SimpleGraph W := L.induce {x : V | x ≠ v}
      have hWcard : Fintype.card W = k - 1 := by
        have h := Fintype.card_subtype_compl (fun x : V => x = v)
        simp only [Fintype.card_unique, hn] at h
        exact h
      have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hWtf : Lw.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
        exact no_triangle_adj htf hab hac hbc
      have hWdeg : ∀ w : W, Lw.degree w ≤ L.degree w.val := by
        intro w
        have hsub : (Lw.neighborFinset w).map (Function.Embedding.subtype _) ⊆ L.neighborFinset w.val := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
          exact (L.mem_neighborFinset _ _).mpr ((Lw.mem_neighborFinset _ _).mp hu)
        have hc := card_le_card hsub
        rw [card_map, Lw.card_neighborFinset_eq_degree, L.card_neighborFinset_eq_degree] at hc
        exact hc
      have hWsum : ∑ w : W, Lw.degree w ≤ 18 := by
        calc
          ∑ w : W, Lw.degree w ≤ ∑ w : W, L.degree w.val := sum_le_sum fun w _ => hWdeg w
          _ = ∑ x ∈ (univ.erase v), L.degree x := by
            refine sum_bij (fun w _ => w.val) (fun w _ => mem_erase.mpr ⟨w.property, mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (mem_erase.mp hx).1⟩, mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          _ ≤ ∑ x : V, L.degree x := sum_le_sum_of_subset (erase_subset v univ)
          _ ≤ 18 := hedges
      exact exists_adj_deg_le_one_erase L v hv (ih (k - 1) (by omega) Lw hWtf hWsum hWne hWcard)
    push Not at hlow
    have hmin2 : ∀ v : V, 2 ≤ L.degree v := fun v => by have := hlow v; omega
    have hk9 : k ≤ 9 := by
      have hsum : 2 * k ≤ ∑ v : V, L.degree v := by
        calc
          2 * k = ∑ _v : V, 2 := by simp [hn, mul_comm]
          _ ≤ ∑ v : V, L.degree v := sum_le_sum fun v _ => hmin2 v
      omega
    by_cases hΔ2 : ∀ v : V, L.degree v ≤ 2
    · exact tf_max_deg_two_le_nine L htf (by omega) hΔ2 hne
    push Not at hΔ2
    obtain ⟨v0, hv0⟩ := hΔ2
    have hk8 : k = 8 := by
      have hsum : 2 * (k - 1) + 3 ≤ ∑ v : V, L.degree v := by
        have h1 : ∑ x ∈ univ.erase v0, 2 ≤ ∑ x ∈ univ.erase v0, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        rw [sum_const, card_erase_of_mem (mem_univ v0), card_univ, hn, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v0)
        omega
      omega
    -- Now k = 8, min degree >= 2, sum of degrees <= 18, and some vertex has degree >= 3!
    by_cases h4 : ∃ v : V, 4 ≤ L.degree v
    · obtain ⟨v, hv⟩ := h4
      have hv4 : L.degree v = 4 := by
        have h1 : ∑ x ∈ univ.erase v, 2 ≤ ∑ x ∈ univ.erase v, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, hn, hk8, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v)
        omega
      have hother2 : ∀ u : V, u ≠ v → L.degree u = 2 := by
        intro u huv
        by_contra hne2
        have hu3 : 3 ≤ L.degree u := by have := hmin2 u; omega
        have h1 : ∑ x ∈ (univ.erase v).erase u, 2 ≤ ∑ x ∈ (univ.erase v).erase u, L.degree x :=
          sum_le_sum fun x _ => hmin2 x
        have hu_mem : u ∈ univ.erase v := mem_erase.mpr ⟨huv, mem_univ u⟩
        rw [sum_const, card_erase_of_mem hu_mem, card_erase_of_mem (mem_univ v),
          card_univ, hn, hk8, smul_eq_mul] at h1
        have h2 := add_sum_erase univ (fun x => L.degree x) (mem_univ v)
        have h3 := add_sum_erase (univ.erase v) (fun x => L.degree x) hu_mem
        omega
      let A := L.neighborFinset v
      let C := (insert v A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v x).mp hx) ((L.mem_neighborFinset v y).mp hy) hxy
      have hvA : v ∉ A := by simp [A]
      have hCcard : C.card = 3 := by
        change (insert v A)ᶜ.card = 3
        rw [card_compl, card_insert_of_notMem hvA, L.card_neighborFinset_eq_degree, hv4, hn, hk8]
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      by_cases hmid : ∃ y ∈ C, ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ L.Adj y x ∧ L.Adj y z
      · obtain ⟨y, hyC, x, hxC, z, hzC, hxz, hyx, hyz⟩ := hmid
        have htri : ({x, y, z} : Finset V) = C := by
          have hsub : ({x, y, z} : Finset V) ⊆ C := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          exact eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem (by simp [hyx.ne.symm, hxz]), card_pair hyz.ne]; omega)
        have hnxz : ¬ L.Adj x z := fun h => no_triangle_adj htf hyx hyz h
        have hyv : y ≠ v := fun h => (mem_compl.mp hyC) (h ▸ mem_insert_self v A)
        have hy2 : L.degree y = 2 := hother2 y hyv
        have hynoA : ∀ u ∈ A, ¬ L.Adj y u := by
          intro u huA hyu
          have hsub : ({x, z, u} : Finset V) ⊆ L.neighborFinset y := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> exact (L.mem_neighborFinset _ _).mpr ‹_›
          have hxu : x ≠ u := fun h => (mem_compl.mp hxC) (mem_insert_of_mem (h ▸ huA))
          have hzu : z ≠ u := fun h => (mem_compl.mp hzC) (mem_insert_of_mem (h ▸ huA))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hxz, hxu]), card_pair hzu,
            L.card_neighborFinset_eq_degree, hy2] at hc
          omega
        apply del1_of_subset_one_zero L (insert y A)
        · refine ⟨v, v, fun a ha b hb hab => ?_⟩
          rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
          · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
          · subst haEq; exact (hynoA b hb' hab).elim
          · subst hbEq; exact (hynoA a ha' hab.symm).elim
          · exact (hAind a ha' b hb' hab).elim
        · intro a ha b hb hab
          have haA : a ∉ A := fun h => ha (mem_insert_of_mem h)
          have hbA : b ∉ A := fun h => hb (mem_insert_of_mem h)
          have hay : a ≠ y := fun h => ha (h ▸ mem_insert_self y A)
          have hby : b ≠ y := fun h => hb (h ▸ mem_insert_self y A)
          obtain ⟨haC, hbC⟩ := hC a haA b hbA hab
          rw [← htri] at haC hbC
          simp only [mem_insert, mem_singleton, hay, hby, false_or] at haC hbC
          rcases haC with rfl | rfl <;> rcases hbC with rfl | rfl
          · exact L.irrefl hab
          · exact hnxz hab
          · exact hnxz hab.symm
          · exact L.irrefl hab
      · push Not at hmid
        apply del1_of_subset_zero_one L A hAind
        by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
        · obtain ⟨a, haC, b, hbC, hab⟩ := hE
          refine ⟨a, b, fun x hx y hy hxy => ?_⟩
          obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            by_cases hyb : y = b
            · exact Or.inl ⟨rfl, hyb⟩
            · exact (hmid x hxC b hbC y hyC (Ne.symm hyb) hab hxy).elim
          · by_cases hxb : x = b
            · subst hxb
              by_cases hya : y = a
              · exact Or.inr ⟨rfl, hya⟩
              · exact (hmid x hxC a haC y hyC (Ne.symm hya) hab.symm hxy).elim
            · by_cases hya : y = a
              · subst hya; exact (hmid y hyC b hbC x hxC (Ne.symm hxb) hab hxy.symm).elim
              · by_cases hyb : y = b
                · subst hyb; exact (hmid y hyC a haC x hxC (Ne.symm hxa) hab.symm hxy.symm).elim
                · have hsub : ({a, b, x, y} : Finset V) ⊆ C := by
                    intro w hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  have hc := card_le_card hsub
                  rw [card_insert_of_notMem (by simp [hab.ne, Ne.symm hxa, Ne.symm hya]),
                    card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]), card_pair hxy.ne] at hc
                  omega
        · push Not at hE
          exact ⟨v, v, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
    · -- Maximum degree is 3 (at most two vertices of degree 3, at least six of degree 2)
      push Not at h4
      have hv03 : L.degree v0 = 3 := by have := h4 v0; omega
      have hatMostOneOther3 : ∀ u w : V, u ≠ v0 → w ≠ v0 → u ≠ w → L.degree u = 3 → L.degree w = 3 → False := by
        intro u w huv hwv huw hu3 hw3
        have hsub : ({v0, u, w} : Finset V) ⊆ univ := subset_univ _
        let R := univ \ {v0, u, w}
        have hRcard : R.card = 5 := by
          rw [card_sdiff_of_subset hsub, card_univ, hn, hk8,
            card_insert_of_notMem (by simp [Ne.symm huv, Ne.symm hwv]), card_pair huw]
        have h1 : ∑ x ∈ R, 2 ≤ ∑ x ∈ R, L.degree x := sum_le_sum fun x _ => hmin2 x
        rw [sum_const, hRcard, smul_eq_mul] at h1
        have hsum : (∑ x ∈ R, L.degree x) + (∑ x ∈ ({v0, u, w} : Finset V), L.degree x) = ∑ x : V, L.degree x :=
          sum_sdiff hsub
        rw [sum_insert (by simp [Ne.symm huv, Ne.symm hwv]), sum_pair huw, hv03, hu3, hw3] at hsum
        omega
      let A := L.neighborFinset v0
      let C := (insert v0 A)ᶜ
      have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ L.Adj x y := fun x hx y hy hxy =>
        no_triangle_adj htf ((L.mem_neighborFinset v0 x).mp hx) ((L.mem_neighborFinset v0 y).mp hy) hxy
      have hv0A : v0 ∉ A := by simp [A]
      have hAcard : A.card = 3 := by rw [L.card_neighborFinset_eq_degree, hv03]
      have hCcard : C.card = 4 := by
        change (insert v0 A)ᶜ.card = 4
        rw [card_compl, card_insert_of_notMem hv0A, hAcard, hn, hk8]
      have hC : ∀ x ∉ A, ∀ y ∉ A, L.Adj x y → x ∈ C ∧ y ∈ C := by
        intro x hx y hy hxy
        have hxv : x ≠ v0 := by rintro rfl; exact hy ((L.mem_neighborFinset x y).mpr hxy)
        have hyv : y ≠ v0 := by rintro rfl; exact hx ((L.mem_neighborFinset y x).mpr hxy.symm)
        exact ⟨mem_compl.mpr (by simp [hxv, hx]), mem_compl.mpr (by simp [hyv, hy])⟩
      have hACdisj : Disjoint A C := disjoint_left.mpr fun x hx hxc => (mem_compl.mp hxc) (mem_insert_of_mem hx)
      have hv0C : v0 ∉ C := by simp [C]
      have hpart : (insert v0 A) ∪ C = univ := by ext x; simp [C]; tauto
      -- Edge count inside C: ∑_{c ∈ C} d_C(c) <= 6 (at most 3 edges in C)
      have hdegA_cross : ∀ a ∈ A, (C.filter (L.Adj a)).card + 1 = L.degree a := by
        intro a ha
        have hEq : insert v0 (C.filter (L.Adj a)) = L.neighborFinset a := by
          ext z
          simp only [mem_insert, mem_filter, L.mem_neighborFinset]
          constructor
          · rintro (hzv | ⟨_, haz⟩)
            · rw [hzv]; exact ((L.mem_neighborFinset v0 a).mp ha).symm
            · exact haz
          · intro haz
            by_cases hzv : z = v0
            · exact Or.inl hzv
            · refine Or.inr ⟨mem_compl.mpr ?_, haz⟩
              intro hz
              rcases mem_insert.mp hz with rfl | hzA
              · exact hzv rfl
              · exact hAind a ha z hzA haz
        have := congrArg Finset.card hEq
        rw [card_insert_of_notMem (fun h => hv0C (mem_filter.mp h).1), L.card_neighborFinset_eq_degree] at this
        exact this
      have hdegC_split : ∀ c ∈ C, (A.filter (L.Adj c)).card + (C.filter (L.Adj c)).card = L.degree c := by
        intro c hc
        have hEq : (A.filter (L.Adj c)) ∪ (C.filter (L.Adj c)) = L.neighborFinset c := by
          ext z
          simp only [mem_union, mem_filter, L.mem_neighborFinset]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro hcz
            have hzv : z ≠ v0 := by
              intro hzv
              rw [hzv] at hcz
              exact (mem_compl.mp hc) (mem_insert_of_mem ((L.mem_neighborFinset v0 c).mpr hcz.symm))
            by_cases hzA : z ∈ A
            · exact Or.inl ⟨hzA, hcz⟩
            · exact Or.inr ⟨mem_compl.mpr (by simp [hzv, hzA]), hcz⟩
        have := congrArg Finset.card hEq
        rw [card_union_of_disjoint (hACdisj.mono (filter_subset _ _) (filter_subset _ _)),
          L.card_neighborFinset_eq_degree] at this
        exact this
      have hcross_eq : ∑ a ∈ A, (C.filter (L.Adj a)).card = ∑ c ∈ C, (A.filter (L.Adj c)).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by simp [L.adj_comm]
      have hsum_all : L.degree v0 + (∑ a ∈ A, L.degree a) + (∑ c ∈ C, L.degree c) = ∑ x : V, L.degree x := by
        have h1 := sum_union (s₁ := insert v0 A) (s₂ := C) (f := fun x => L.degree x)
          (disjoint_compl_right)
        rw [hpart, sum_insert hv0A] at h1
        omega
      have hsumC_le6 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 6 := by
        have hA_ge : 3 ≤ ∑ a ∈ A, (C.filter (L.Adj a)).card := by
          have : ∑ a ∈ A, 1 ≤ ∑ a ∈ A, (C.filter (L.Adj a)).card := sum_le_sum fun a ha => by
            have := hdegA_cross a ha; have := hmin2 a; omega
          simpa [hAcard] using this
        have hAsum : ∑ a ∈ A, L.degree a = (∑ a ∈ A, (C.filter (L.Adj a)).card) + 3 := by
          have h1 : ∑ a ∈ A, ((C.filter (L.Adj a)).card + 1) = ∑ a ∈ A, L.degree a :=
            sum_congr rfl hdegA_cross
          rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at h1
          exact h1.symm
        have hCsum : ∑ c ∈ C, L.degree c =
            (∑ c ∈ C, (A.filter (L.Adj c)).card) + (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
          rw [← sum_add_distrib]
          exact (sum_congr rfl hdegC_split).symm
        omega
      -- Helper: if some y ∈ C has d_C(y) >= 2 and moving y to A gives <= 1 bad edge total!
      -- Check if ∃ y ∈ C with d_C(y) >= 2:
      by_cases hdeg2 : ∃ y ∈ C, 2 ≤ (C.filter (L.Adj y)).card
      · -- Even better: check if there is a y ∈ C with d_C(y) >= 2 AND (d_A(y) = 0 OR e(C \ {y}) = 0)!
        have hgood_y : ∃ y ∈ C,
            ((A.filter (L.Adj y)).card = 0 ∧
              ∃ a b : V, ∀ u ∈ C.erase y, ∀ w ∈ C.erase y, L.Adj u w → (u = a ∧ w = b) ∨ (u = b ∧ w = a)) ∨
            ((A.filter (L.Adj y)).card ≤ 1 ∧
              ∀ u ∈ C.erase y, ∀ w ∈ C.erase y, ¬ L.Adj u w) := by
          -- Helper: sum of d_C over C.erase y is <= 2 iff at most 1 edge in C.erase y; = 0 iff 0 edges.
          have herase_sum : ∀ y ∈ C,
              (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) + 2 * (C.filter (L.Adj y)).card =
                ∑ c ∈ C, (C.filter (L.Adj c)).card := by
            intro y hy
            have h1 := add_sum_erase C (fun c => (C.filter (L.Adj c)).card) hy
            have h2 : ∀ u ∈ C.erase y,
                (C.filter (L.Adj u)).card = ((C.erase y).filter (L.Adj u)).card + if L.Adj u y then 1 else 0 := by
              intro u hu
              by_cases huy : L.Adj u y
              · have heq : C.filter (L.Adj u) = insert y ((C.erase y).filter (L.Adj u)) := by
                  ext w
                  simp only [mem_filter, mem_insert, mem_erase]
                  constructor
                  · rintro ⟨hwC, huw⟩
                    by_cases hwy : w = y
                    · exact Or.inl hwy
                    · exact Or.inr ⟨⟨hwy, hwC⟩, huw⟩
                  · rintro (rfl | ⟨⟨_, hwC⟩, huw⟩)
                    · exact ⟨hy, huy⟩
                    · exact ⟨hwC, huw⟩
                rw [heq, card_insert_of_notMem (by simp), if_pos huy]
              · have heq : C.filter (L.Adj u) = (C.erase y).filter (L.Adj u) := by
                  ext w
                  simp only [mem_filter, mem_erase]
                  constructor
                  · rintro ⟨hwC, huw⟩; exact ⟨⟨fun h => huy (h ▸ huw), hwC⟩, huw⟩
                  · rintro ⟨⟨_, hwC⟩, huw⟩; exact ⟨hwC, huw⟩
                rw [heq, if_neg huy, add_zero]
            have h3 : ∑ u ∈ C.erase y, (if L.Adj u y then 1 else 0) = (C.filter (L.Adj y)).card := by
              rw [← card_filter]
              congr 1
              ext u
              simp only [mem_filter, mem_erase]
              constructor
              · rintro ⟨⟨_, huC⟩, huy⟩; exact ⟨huC, huy.symm⟩
              · rintro ⟨huC, hyu⟩; exact ⟨⟨hyu.ne.symm, huC⟩, hyu.symm⟩
            have hsum_e : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card =
                (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) + (C.filter (L.Adj y)).card := by
              rw [← h3, ← sum_add_distrib]
              exact sum_congr rfl h2
            omega
          have hatmost1_of_sum_le2 : ∀ (S : Finset V), (∑ u ∈ S, (S.filter (L.Adj u)).card) ≤ 2 →
              ∃ a b : V, ∀ u ∈ S, ∀ w ∈ S, L.Adj u w → (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
            intro S hS
            by_cases hE : ∃ a ∈ S, ∃ b ∈ S, L.Adj a b
            · obtain ⟨a, ha, b, hb, hab⟩ := hE
              refine ⟨a, b, fun u hu w hw huw => ?_⟩
              by_contra hne
              have hdistinct : ¬ (({a, b} : Finset V) = {u, w}) := by
                intro heq
                have huin : u ∈ ({a, b} : Finset V) := heq ▸ mem_insert_self u {w}
                have hwin : w ∈ ({a, b} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
                rcases mem_insert.mp huin with huEq | huin <;> rcases mem_insert.mp hwin with hwEq | hwin
                · exact L.irrefl (huEq ▸ hwEq ▸ huw)
                · exact hne (Or.inl ⟨huEq, mem_singleton.mp hwin⟩)
                · exact hne (Or.inr ⟨mem_singleton.mp huin, hwEq⟩)
                · exact L.irrefl (mem_singleton.mp huin ▸ mem_singleton.mp hwin ▸ huw)
              -- Sum of degrees over S is >= 4 since two distinct edges exist!
              -- Wait: count ordered adjacent pairs (x, y) in S × S:
              have hpairs : ∑ x ∈ S, (S.filter (L.Adj x)).card =
                  ((S ×ˢ S).filter (fun p => L.Adj p.1 p.2)).card := by
                rw [card_filter, sum_product]
                exact sum_congr rfl fun x _ => by rw [card_filter]
              have hsub4 : ({(a, b), (b, a), (u, w), (w, u)} : Finset (V × V)) ⊆
                  (S ×ˢ S).filter (fun p => L.Adj p.1 p.2) := by
                intro p hp
                simp only [mem_insert, mem_singleton] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hab.symm⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hw⟩, huw⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hu⟩, huw.symm⟩
              have h1 : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
              have h2 : (u, w) ≠ (w, u) := fun h => huw.ne (congrArg Prod.fst h)
              have h3 : (a, b) ≠ (u, w) := fun h => hne (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
              have h4' : (a, b) ≠ (w, u) := fun h => hne (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
              have h5 : (b, a) ≠ (u, w) := fun h => hne (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
              have h6 : (b, a) ≠ (w, u) := fun h => hne (Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
              have hc := card_le_card hsub4
              rw [card_insert_of_notMem (by simp [h1, h3, h4']),
                card_insert_of_notMem (by simp [h5, h6]), card_pair h2] at hc
              omega
            · push Not at hE
              exact ⟨v0, v0, fun u hu w hw huw => (hE u hu w hw huw).elim⟩
          have hzero_of_sum_eq0 : ∀ (S : Finset V), (∑ u ∈ S, (S.filter (L.Adj u)).card) = 0 →
              ∀ u ∈ S, ∀ w ∈ S, ¬ L.Adj u w := by
            intro S hS u hu w hw huw
            have h0 := (sum_eq_zero_iff.mp hS) u hu
            exact Finset.notMem_empty w (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨hw, huw⟩)
          obtain ⟨y, hyC, hy2⟩ := hdeg2
          have hy_rem := herase_sum y hyC
          by_cases hrem0 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = 0
          · refine ⟨y, hyC, Or.inr ⟨?_, hzero_of_sum_eq0 _ hrem0⟩⟩
            have := hdegC_split y hyC; have := h4 y; omega
          · -- Remainder sum is > 0 (so >= 2) and <= 2, hence d_C(y) = 2 and sum_C = 6!
            have hyd2 : (C.filter (L.Adj y)).card = 2 := by omega
            have hrem2 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card ≤ 2 := by omega
            by_cases hyA0 : (A.filter (L.Adj y)).card = 0
            · exact ⟨y, hyC, Or.inl ⟨hyA0, hatmost1_of_sum_le2 _ hrem2⟩⟩
            · -- y has degree 3 (d_A(y) = 1, d_C(y) = 2), and ∑_{c ∈ C} d_C(c) = 6 on 4 vertices!
              -- Look at the 3 vertices of C.erase y: their sum of d_C is 6 - 2 = 4, so SOME z ∈ C.erase y has d_C(z) >= 2!
              have hy3 : L.degree y = 3 := by have := hdegC_split y hyC; have := h4 y; omega
              have hrem_even : Even (∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card) := by
                let Ly := L.induce ((C.erase y : Finset V) : Set V)
                have hEq : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = ∑ u : C.erase y, Ly.degree u := by
                  refine sum_bij (fun u hu => ⟨u, hu⟩) (fun _ _ => mem_univ _)
                    (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
                  intro u hu
                  rw [← Ly.card_neighborFinset_eq_degree]
                  refine card_bij (fun z hz => ⟨z, (mem_filter.mp hz).1⟩)
                    (fun z hz => (Ly.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
                    (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun z hz => ⟨z.val, mem_filter.mpr ⟨z.property, (Ly.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
                rw [hEq]
                exact ⟨Ly.edgeFinset.card, by simpa [two_mul] using Ly.sum_degrees_eq_twice_card_edges⟩
              have hrem_eq2 : ∑ u ∈ C.erase y, ((C.erase y).filter (L.Adj u)).card = 2 := by
                obtain ⟨q, hq⟩ := hrem_even; omega
              have hsum_er : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card = 4 := by
                have := add_sum_erase C (fun c => (C.filter (L.Adj c)).card) hyC
                omega
              have hex_z : ∃ z ∈ C.erase y, 2 ≤ (C.filter (L.Adj z)).card := by
                by_contra! hall1
                have hle : ∑ u ∈ C.erase y, (C.filter (L.Adj u)).card ≤ ∑ _u ∈ C.erase y, 1 :=
                  sum_le_sum fun u hu => by have := hall1 u hu; omega
                rw [sum_const, card_erase_of_mem hyC, hCcard, smul_eq_mul] at hle
                omega
              obtain ⟨z, hzE, hz2⟩ := hex_z
              have hzC : z ∈ C := mem_of_mem_erase hzE
              have hzy : z ≠ y := (mem_erase.mp hzE).1
              have hyv0 : y ≠ v0 := fun h => hv0C (h ▸ hyC)
              have hzv0 : z ≠ v0 := fun h => hv0C (h ▸ hzC)
              have hzdeg2 : L.degree z = 2 := by
                by_contra hne2
                have hz3 : L.degree z = 3 := by have := hmin2 z; have := h4 z; omega
                exact hatMostOneOther3 y z hyv0 hzv0 hzy.symm hy3 hz3
              have hzA0 : (A.filter (L.Adj z)).card = 0 := by have := hdegC_split z hzC; omega
              have hz_rem := herase_sum z hzC
              exact ⟨z, hzC, Or.inl ⟨hzA0, hatmost1_of_sum_le2 _ (by omega)⟩⟩
        obtain ⟨y, hyC, hcase⟩ := hgood_y
        rcases hcase with ⟨hyA0, a, b, hab⟩ | ⟨hyA1, hnoB⟩
        · -- Move y to A: A ∪ {y} is independent, rest has at most 1 edge!
          apply del1_of_subset_zero_one L (insert y A)
          · intro u hu w hw huw
            rcases mem_insert.mp hu with huEq | hu' <;> rcases mem_insert.mp hw with hwEq | hw'
            · exact L.irrefl (huEq ▸ hwEq ▸ huw)
            · subst huEq; exact Finset.notMem_empty w (card_eq_zero.mp hyA0 ▸ mem_filter.mpr ⟨hw', huw⟩)
            · subst hwEq; exact Finset.notMem_empty u (card_eq_zero.mp hyA0 ▸ mem_filter.mpr ⟨hu', huw.symm⟩)
            · exact hAind u hu' w hw' huw
          · refine ⟨a, b, fun u hu w hw huw => ?_⟩
            have huA : u ∉ A := fun h => hu (mem_insert_of_mem h)
            have hwA : w ∉ A := fun h => hw (mem_insert_of_mem h)
            have huy : u ≠ y := fun h => hu (h ▸ mem_insert_self y A)
            have hwy : w ≠ y := fun h => hw (h ▸ mem_insert_self y A)
            obtain ⟨huC, hwC⟩ := hC u huA w hwA huw
            exact hab u (mem_erase.mpr ⟨huy, huC⟩) w (mem_erase.mpr ⟨hwy, hwC⟩) huw
        · -- Move y to A: A ∪ {y} has <= 1 edge, rest has 0 edges!
          apply del1_of_subset_one_zero L (insert y A)
          · by_cases hnb : ∃ u ∈ A, L.Adj y u
            · obtain ⟨u, huA, hyu⟩ := hnb
              refine ⟨y, u, fun a ha b hb hab => ?_⟩
              rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
              · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
              · subst haEq; exact Or.inl ⟨rfl, card_le_one_iff.mp hyA1 (mem_filter.mpr ⟨hb', hab⟩) (mem_filter.mpr ⟨huA, hyu⟩)⟩
              · subst hbEq; exact Or.inr ⟨card_le_one_iff.mp hyA1 (mem_filter.mpr ⟨ha', hab.symm⟩) (mem_filter.mpr ⟨huA, hyu⟩), rfl⟩
              · exact (hAind a ha' b hb' hab).elim
            · push Not at hnb
              refine ⟨v0, v0, fun a ha b hb hab => ?_⟩
              rcases mem_insert.mp ha with haEq | ha' <;> rcases mem_insert.mp hb with hbEq | hb'
              · exact (L.irrefl (haEq ▸ hbEq ▸ hab)).elim
              · subst haEq; exact (hnb b hb' hab).elim
              · subst hbEq; exact (hnb a ha' hab.symm).elim
              · exact (hAind a ha' b hb' hab).elim
          · intro u hu w hw huw
            have huA : u ∉ A := fun h => hu (mem_insert_of_mem h)
            have hwA : w ∉ A := fun h => hw (mem_insert_of_mem h)
            have huy : u ≠ y := fun h => hu (h ▸ mem_insert_self y A)
            have hwy : w ≠ y := fun h => hw (h ▸ mem_insert_self y A)
            obtain ⟨huC, hwC⟩ := hC u huA w hwA huw
            exact hnoB u (mem_erase.mpr ⟨huy, huC⟩) w (mem_erase.mpr ⟨hwy, hwC⟩) huw
      · -- No vertex in C has d_C >= 2! So every c ∈ C has d_C(c) <= 1!
        push Not at hdeg2
        have hdC1 : ∀ c ∈ C, (C.filter (L.Adj c)).card ≤ 1 := fun c hc => by have := hdeg2 c hc; omega
        by_cases hsumC2 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 2
        · -- At most 1 edge in C! Just take A = N(v0)!
          apply del1_of_subset_zero_one L A hAind
          by_cases hE : ∃ a ∈ C, ∃ b ∈ C, L.Adj a b
          · obtain ⟨a, haC, b, hbC, hab⟩ := hE
            refine ⟨a, b, fun x hx y hy hxy => ?_⟩
            obtain ⟨hxC, hyC⟩ := hC x hx y hy hxy
            by_contra hne
            have hpairs : ∑ u ∈ C, (C.filter (L.Adj u)).card =
                ((C ×ˢ C).filter (fun p => L.Adj p.1 p.2)).card := by
              rw [card_filter, sum_product]
              exact sum_congr rfl fun u _ => by rw [card_filter]
            have hsub4 : ({(a, b), (b, a), (x, y), (y, x)} : Finset (V × V)) ⊆
                (C ×ˢ C).filter (fun p => L.Adj p.1 p.2) := by
              intro p hp
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨haC, hbC⟩, hab⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hbC, haC⟩, hab.symm⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hxC, hyC⟩, hxy⟩
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hyC, hxC⟩, hxy.symm⟩
            have h1 : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
            have h2 : (x, y) ≠ (y, x) := fun h => hxy.ne (congrArg Prod.fst h)
            have h3 : (a, b) ≠ (x, y) := fun h => hne (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
            have h4' : (a, b) ≠ (y, x) := fun h => hne (Or.inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
            have h5 : (b, a) ≠ (x, y) := fun h => hne (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)
            have h6 : (b, a) ≠ (y, x) := fun h => hne (Or.inl ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
            have hc := card_le_card hsub4
            rw [card_insert_of_notMem (by simp [h1, h3, h4']),
              card_insert_of_notMem (by simp [h5, h6]), card_pair h2] at hc
            omega
          · push Not at hE
            exact ⟨v0, v0, fun x hx y hy hxy => (hE x (hC x hx y hy hxy).1 y (hC x hx y hy hxy).2 hxy).elim⟩
        · -- 2K2 in C: ∑_{c ∈ C} d_C(c) = 4, every c ∈ C has d_C(c) = 1 and d_A(c) = 1!
          have hsumC4 : ∑ c ∈ C, (C.filter (L.Adj c)).card = 4 := by
            have hle4 : ∑ c ∈ C, (C.filter (L.Adj c)).card ≤ 4 := by
              calc
                _ ≤ ∑ _c ∈ C, 1 := sum_le_sum hdC1
                _ = 4 := by simp [hCcard]
            -- Parity: sum of degrees in induced graph C is even!
            have heven : Even (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
              let LC := L.induce (C : Set V)
              have hEq : ∑ c ∈ C, (C.filter (L.Adj c)).card = ∑ c : C, LC.degree c := by
                refine sum_bij (fun c hc => ⟨c, hc⟩) (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) ?_
                intro c hc
                rw [← LC.card_neighborFinset_eq_degree]
                refine card_bij (fun z hz => ⟨z, (mem_filter.mp hz).1⟩)
                  (fun z hz => (LC.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun z hz => ⟨z.val, mem_filter.mpr ⟨z.property, (LC.mem_neighborFinset _ _).mp hz⟩, rfl⟩)
              rw [hEq]
              exact ⟨LC.edgeFinset.card, by simpa [two_mul] using LC.sum_degrees_eq_twice_card_edges⟩
            obtain ⟨t, ht⟩ := heven
            omega
          have hcross4 : ∑ c ∈ C, (A.filter (L.Adj c)).card = 4 := by
            have hge4 : 4 ≤ ∑ c ∈ C, (A.filter (L.Adj c)).card := by
              have : ∑ c ∈ C, 1 ≤ ∑ c ∈ C, (A.filter (L.Adj c)).card := sum_le_sum fun c hc => by
                have := hdegC_split c hc; have := hmin2 c; have := hdC1 c hc; omega
              simpa [hCcard] using this
            have hAsum : ∑ a ∈ A, L.degree a = (∑ a ∈ A, (C.filter (L.Adj a)).card) + 3 := by
              have h1 : ∑ a ∈ A, ((C.filter (L.Adj a)).card + 1) = ∑ a ∈ A, L.degree a :=
                sum_congr rfl hdegA_cross
              rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at h1
              exact h1.symm
            have hCsum : ∑ c ∈ C, L.degree c =
                (∑ c ∈ C, (A.filter (L.Adj c)).card) + (∑ c ∈ C, (C.filter (L.Adj c)).card) := by
              rw [← sum_add_distrib]
              exact (sum_congr rfl hdegC_split).symm
            omega
          have hdA1 : ∀ c ∈ C, (A.filter (L.Adj c)).card = 1 := by
            intro c hc
            have hge : ∀ u ∈ C, 1 ≤ (A.filter (L.Adj u)).card := fun u hu => by
              have := hdegC_split u hu; have := hmin2 u; have := hdC1 u hu; omega
            by_contra hne1
            have hgt : 2 ≤ (A.filter (L.Adj c)).card := by have := hge c hc; omega
            have h1 := add_sum_erase C (fun u => (A.filter (L.Adj u)).card) hc
            have h2 : ∑ u ∈ C.erase c, 1 ≤ ∑ u ∈ C.erase c, (A.filter (L.Adj u)).card :=
              sum_le_sum fun u hu => hge u (mem_of_mem_erase hu)
            rw [sum_const, card_erase_of_mem hc, hCcard, smul_eq_mul] at h2
            omega
          -- By Pigeonhole on A (card 3) and ∑_{a ∈ A} |C.filter (L.Adj a)| = 4, some a ∈ A has >= 2 neighbors in C!
          have hex_a : ∃ a ∈ A, 2 ≤ (C.filter (L.Adj a)).card := by
            by_contra! hall
            have hle : ∑ a ∈ A, (C.filter (L.Adj a)).card ≤ ∑ _a ∈ A, 1 :=
              sum_le_sum fun a ha => by have := hall a ha; omega
            rw [sum_const, hAcard, smul_eq_mul] at hle
            omega
          obtain ⟨a, haA, ha2⟩ := hex_a
          -- Move a out of A and move C.filter (L.Adj a) into A!
          let S := (A.erase a) ∪ (C.filter (L.Adj a))
          apply del1_of_subset_zero_one L S
          · intro x hx y hy hxy
            rcases mem_union.mp hx with hxA | hxC <;> rcases mem_union.mp hy with hyA | hyC
            · exact hAind x (mem_of_mem_erase hxA) y (mem_of_mem_erase hyA) hxy
            · -- y ∈ C, L.Adj a y, and x ∈ A.erase a with L.Adj x y -> d_A(y) >= 2, contradiction!
              have h1 : a ∈ A.filter (L.Adj y) := mem_filter.mpr ⟨haA, (mem_filter.mp hyC).2.symm⟩
              have h2 : x ∈ A.filter (L.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase hxA, hxy.symm⟩
              have hne : x ≠ a := (mem_erase.mp hxA).1
              have hc := card_le_one_iff.mp (by rw [hdA1 y (mem_filter.mp hyC).1]) h2 h1
              exact hne hc
            · have h1 : a ∈ A.filter (L.Adj x) := mem_filter.mpr ⟨haA, (mem_filter.mp hxC).2.symm⟩
              have h2 : y ∈ A.filter (L.Adj x) := mem_filter.mpr ⟨mem_of_mem_erase hyA, hxy⟩
              have hne : y ≠ a := (mem_erase.mp hyA).1
              have hc := card_le_one_iff.mp (by rw [hdA1 x (mem_filter.mp hxC).1]) h2 h1
              exact hne hc
            · -- x, y both adjacent to a -> triangle a-x-y!
              exact no_triangle_adj htf (mem_filter.mp hxC).2 (mem_filter.mp hyC).2 hxy
          · -- Show the ONLY possible edge outside S is {v0, a}!
            -- First show |C.filter (L.Adj a)| = 2 and the remaining 2 vertices of C are NOT adjacent!
            have ha_eq2 : (C.filter (L.Adj a)).card = 2 := by
              have := hdegA_cross a haA; have := h4 a; omega
            let C1 := C.filter (L.Adj a)
            let C2 := C \ C1
            have hC2card : C2.card = 2 := by
              rw [card_sdiff_of_subset (filter_subset _ _), hCcard, ha_eq2]
            -- Every vertex in C has d_C = 1 (since sum = 4 and all <= 1)
            have hdC_eq1 : ∀ c ∈ C, (C.filter (L.Adj c)).card = 1 := by
              intro c hc
              by_contra hne1
              have h0 : (C.filter (L.Adj c)).card = 0 := by have := hdC1 c hc; omega
              have h1 := add_sum_erase C (fun u => (C.filter (L.Adj u)).card) hc
              have h2 : ∑ u ∈ C.erase c, (C.filter (L.Adj u)).card ≤ ∑ _u ∈ C.erase c, 1 :=
                sum_le_sum fun u hu => hdC1 u (mem_of_mem_erase hu)
              rw [sum_const, card_erase_of_mem hc, hCcard, smul_eq_mul] at h2
              omega
            -- No two vertices in C1 are adjacent (triangle-free with a!), so each of the 2 vertices in C1
            -- has its unique C-neighbor in C2! Those 2 neighbors in C2 are distinct (since each vertex in C2 has d_C = 1).
            -- Hence NO two vertices in C2 are adjacent!
            have hC2ind : ∀ x ∈ C2, ∀ y ∈ C2, ¬ L.Adj x y := by
              intro x hx y hy hxy
              -- Every u ∈ C1 has its unique C-neighbor in C2, and since x,y ∈ C2 are adjacent to each other,
              -- neither x nor y can be adjacent to any u ∈ C1 (else d_C(x) >= 2)!
              obtain ⟨u, hu⟩ := card_pos.mp (by rw [ha_eq2]; omega : 0 < C1.card)
              have huC : u ∈ C := (mem_filter.mp hu).1
              obtain ⟨w, hw⟩ := card_pos.mp (by rw [hdC_eq1 u huC]; omega)
              have hwC : w ∈ C := (mem_filter.mp hw).1
              have huw : L.Adj u w := (mem_filter.mp hw).2
              have hwC2 : w ∈ C2 := by
                refine mem_sdiff.mpr ⟨hwC, fun hwC1 => ?_⟩
                exact no_triangle_adj htf (mem_filter.mp hu).2 (mem_filter.mp hwC1).2 huw
              have hpair : ({x, y} : Finset V) = C2 := eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩)
                (by rw [card_pair hxy.ne, hC2card])
              rw [← hpair] at hwC2
              rcases mem_insert.mp hwC2 with hwx | hwC2
              · rw [hwx] at huw
                have : ({y, u} : Finset V) ⊆ C.filter (L.Adj x) := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hxy⟩
                  · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨huC, huw.symm⟩
                have hyu : y ≠ u := fun h => (mem_sdiff.mp hy).2 (h ▸ hu)
                have hc := card_le_card this
                rw [card_pair hyu, hdC_eq1 x (mem_sdiff.mp hx).1] at hc
                omega
              · rw [mem_singleton.mp hwC2] at huw
                have : ({x, u} : Finset V) ⊆ C.filter (L.Adj y) := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz
                  · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hxy.symm⟩
                  · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨huC, huw.symm⟩
                have hxu : x ≠ u := fun h => (mem_sdiff.mp hx).2 (h ▸ hu)
                have hc := card_le_card this
                rw [card_pair hxu, hdC_eq1 y (mem_sdiff.mp hy).1] at hc
                omega
            refine ⟨v0, a, fun x hx y hy hxy => ?_⟩
            have hmemOut : ∀ z, z ∉ S → z = v0 ∨ z = a ∨ z ∈ C2 := by
              intro z hz
              by_cases hzv : z = v0
              · exact Or.inl hzv
              by_cases hza : z = a
              · exact Or.inr (Or.inl hza)
              right; right
              have hzA : z ∉ A := fun h => hz (mem_union_left _ (mem_erase.mpr ⟨hza, h⟩))
              have hzC : z ∈ C := mem_compl.mpr (by simp [hzv, hzA])
              exact mem_sdiff.mpr ⟨hzC, fun h => hz (mem_union_right _ h)⟩
            rcases hmemOut x hx with hxv | hxa | hx2 <;> rcases hmemOut y hy with hyv | hya | hy2
            · exact (L.irrefl (hxv ▸ hyv ▸ hxy)).elim
            · exact Or.inl ⟨hxv, hya⟩
            · rw [hxv] at hxy
              exact ((mem_compl.mp (mem_sdiff.mp hy2).1) (mem_insert_of_mem ((L.mem_neighborFinset v0 y).mpr hxy))).elim
            · exact Or.inr ⟨hxa, hyv⟩
            · exact (L.irrefl (hxa ▸ hya ▸ hxy)).elim
            · rw [hxa] at hxy
              exact ((mem_sdiff.mp hy2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy2).1, hxy⟩)).elim
            · rw [hyv] at hxy
              exact ((mem_compl.mp (mem_sdiff.mp hx2).1) (mem_insert_of_mem ((L.mem_neighborFinset v0 x).mpr hxy.symm))).elim
            · rw [hya] at hxy
              exact ((mem_sdiff.mp hx2).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx2).1, hxy.symm⟩)).elim
            · exact (hC2ind x hx2 y hy2 hxy).elim


private def GoodColor {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)

private def TriCol {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, GoodColor G c

private lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (hB : k ≤ B.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B)) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  have hT : G.IsCliqueTransversal Bᶜ := by
    intro K hK
    by_contra h
    apply hfree K hK
    intro x hx
    by_contra hxB
    exact h ⟨x, hx, mem_compl.mpr hxB⟩
  have hs : G.cliqueTransversalNumber ≤ Bᶜ.card := csInf_le' ⟨Bᶜ, hT, rfl⟩
  rw [card_compl, Fintype.card_fin] at hs
  omega

private lemma free_of_good_color {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool) (hc : GoodColor G c) :
    ∃ B : Finset (Fin n), Erdos151.H n ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B) := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun x y h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl (by rwa [Sym2.eq_swap]))
      (fun h2 => Or.inr (fun ⟨w, hw1, hw2⟩ => h2 ⟨w, hw2, hw1⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    have hG3 : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_triple_iff.mpr ⟨hxy.1, hxz.1, hyz.1⟩
    have cxy : c s(x, y) = true := hxy.2.resolve_right (fun h => h ⟨z, hxz.1, hyz.1⟩)
    have cxz : c s(x, z) = true := hxz.2.resolve_right (fun h => h ⟨y, hxy.1, hyz.1.symm⟩)
    have cyz : c s(y, z) = true := hyz.2.resolve_right (fun h => h ⟨x, hxy.1.symm, hxz.1.symm⟩)
    obtain ⟨_, a, ha, b, hb, hab, hcab⟩ := hc {x, y, z} hG3
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · simp [cxy] at hcab
    · simp [cxz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cxy] at hcab
    · exact hab rfl
    · simp [cyz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cxz] at hcab
    · rw [Sym2.eq_swap] at hcab; simp [cyz] at hcab
    · exact hab rfl
  obtain ⟨B, hB⟩ := Erdos151ThresholdTwelve.ThresholdNine.independent_at_threshold n F hF
  refine ⟨B, hB.card_eq.ge, ?_⟩
  intro K hK hKB
  have hK2 : 2 ≤ K.card := hK.2
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
  have hGxy : G.Adj x y := hK.1.1 hx hy hxy
  have hnotF : ¬ F.Adj x y := fun h => hB.isIndepSet (hKB hx) (hKB hy) hxy h
  by_cases htri : ∃ w, G.Adj x w ∧ G.Adj y w
  · -- If K has size 2, adding w contradicts maximality; so K has size ≥ 3!
    by_cases hK3 : 3 ≤ K.card
    · obtain ⟨z, hzK, hzx, hzy⟩ : ∃ z ∈ K, z ≠ x ∧ z ≠ y := by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ K := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hpos : 0 < (K \ {x, y}).card := by
          rw [card_sdiff_of_subset hsub, card_pair hxy]; omega
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        obtain ⟨hzK, hzN⟩ := mem_sdiff.mp hz
        exact ⟨z, hzK, fun h => hzN (by simp [h]), fun h => hzN (by simp [h])⟩
      have hG3 : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
        is3Clique_triple_iff.mpr ⟨hGxy, hK.1.1 hx hzK hzx.symm, hK.1.1 hy hzK hzy.symm⟩
      obtain ⟨⟨a, ha, b, hb, hab, hct⟩, _⟩ := hc {x, y, z} hG3
      have haK : a ∈ K := by
        simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hbK : b ∈ K := by
        simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> assumption
      have hFab : F.Adj a b := ⟨hK.1.1 haK hbK hab, Or.inl hct⟩
      exact hB.isIndepSet (hKB haK) (hKB hbK) hab hFab
    · obtain ⟨w, hwx, hwy⟩ := htri
      have hKeq : K = {x, y} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        · rw [card_pair hxy]; omega
      have hcl : G.IsClique (↑(insert w K) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [hKeq] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwK : w ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [hKeq] using hwK
      exact this.elim hwx.ne.symm hwy.ne.symm
  · exact hnotF ⟨hGxy, Or.inr htri⟩

private lemma bound_of_triCol {n : ℕ} (G : SimpleGraph (Fin n)) (h : TriCol G) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨B, hBcard, hBfree⟩ := free_of_good_color G c hc
  exact transversal_le_of_free G B hBcard hBfree

private lemma exists_minimal_uncol {n : ℕ} (G : SimpleGraph (Fin n)) (hbad : ¬ TriCol G) :
    ∃ C ≤ G, ¬ TriCol C ∧ ∀ D : SimpleGraph (Fin n), D < C → TriCol D := by
  classical
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun Q : SimpleGraph (Fin n) => ¬ TriCol Q) G hbad
  refine ⟨C, hCG, hmin.1, fun D hD => ?_⟩
  by_contra hDb
  exact hD.not_ge (hmin.2 hDb hD.le)

private lemma core_delete_edge_col {n : ℕ} {C : SimpleGraph (Fin n)}
    (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    {e : Sym2 (Fin n)} (he : e ∈ C.edgeSet) : TriCol (C.deleteEdges {e}) := by
  apply hmin
  refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
  intro hEq
  have hab : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
  rw [hEq] at hab
  exact hab he

private lemma core_nonempty {n : ℕ} {C : SimpleGraph (Fin n)} (hbad : ¬ TriCol C) :
    ∃ u v, C.Adj u v := by
  by_contra! hno
  apply hbad
  refine ⟨fun _ => false, fun t ht => ?_⟩
  obtain ⟨a, b, _, hab, _, _, _⟩ := is3Clique_iff.mp ht
  exact (hno a b hab).elim

private lemma core_two_common {n : ℕ} {C : SimpleGraph (Fin n)}
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  classical
  by_contra! hle1
  have he : s(a, b) ∈ C.edgeSet := hab
  obtain ⟨c, hc⟩ := core_delete_edge_col hmin he
  let S := univ.filter fun w => C.Adj w a ∧ C.Adj w b
  have hS1 : S.card ≤ 1 := by
    rw [card_le_one_iff]
    intro w z hw hz
    by_contra hne
    have hw' := (mem_filter.mp hw).2
    have hz' := (mem_filter.mp hz).2
    exact hle1 w z hne hw'.1 hw'.2 hz'.1 hz'.2
  let col : Bool :=
    if h : S.Nonempty then !c s(h.choose, a) else false
  let c' : Sym2 (Fin n) → Bool := fun e => if e = s(a, b) then col else c e
  apply hbad
  refine ⟨c', fun t ht => ?_⟩
  by_cases hab_in : a ∈ t ∧ b ∈ t
  · obtain ⟨ha, hb⟩ := hab_in
    obtain ⟨w, hw, hwa, hwb⟩ : ∃ w ∈ t, w ≠ a ∧ w ≠ b := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ t := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      have hpos : 0 < (t \ {a, b}).card := by
        rw [card_sdiff_of_subset hsub, card_pair hab.ne, ht.card_eq]; omega
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      obtain ⟨hwt, hwN⟩ := mem_sdiff.mp hw
      exact ⟨w, hwt, fun h => hwN (by simp [h]), fun h => hwN (by simp [h])⟩
    have hwaC : C.Adj w a := ht.1 hw ha hwa
    have hwbC : C.Adj w b := ht.1 hw hb hwb
    have hwS : w ∈ S := mem_filter.mpr ⟨mem_univ _, hwaC, hwbC⟩
    have hSne : S.Nonempty := ⟨w, hwS⟩
    have hwEq : hSne.choose = w := card_le_one_iff.mp hS1 hSne.choose_spec hwS
    have hne_wa : s(w, a) ≠ s(a, b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwa h1
      · exact hwb h1
    have hcab : c' s(a, b) = !c s(w, a) := by simp [c', col, hSne, hwEq]
    have hcwa : c' s(w, a) = c s(w, a) := by simp [c', hne_wa]
    cases hcw : c s(w, a)
    · exact ⟨⟨a, ha, b, hb, hab.ne, by simp [hcab, hcw]⟩,
             ⟨w, hw, a, ha, hwa, by simp [hcwa, hcw]⟩⟩
    · exact ⟨⟨w, hw, a, ha, hwa, by simp [hcwa, hcw]⟩,
             ⟨a, ha, b, hb, hab.ne, by simp [hcab, hcw]⟩⟩
  · have ht' : (C.deleteEdges {s(a, b)}).IsNClique 3 t := by
      refine ⟨?_, ht.card_eq⟩
      intro x hx y hy hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
      intro hEq
      change s(x, y) = s(a, b) at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_in ⟨hx, hy⟩
      · exact hab_in ⟨hy, hx⟩
    obtain ⟨⟨x, hx, y, hy, hxy, hct⟩, ⟨u, hu, v, hv, huv, hcf⟩⟩ := hc t ht'
    have hne1 : s(x, y) ≠ s(a, b) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_in ⟨hx, hy⟩
      · exact hab_in ⟨hy, hx⟩
    have hne2 : s(u, v) ≠ s(a, b) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_in ⟨hu, hv⟩
      · exact hab_in ⟨hv, hu⟩
    exact ⟨⟨x, hx, y, hy, hxy, by simp [c', hne1, hct]⟩,
           ⟨u, hu, v, hv, huv, by simp [c', hne2, hcf]⟩⟩

private lemma del1_to_vertex_coloring {V : Type*} (L : SimpleGraph V)
    (side : V → Bool) (a b : V)
    (hdel : ∀ x y, L.Adj x y → side x = side y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (c : V → V → Bool) (hcs : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  by_cases hbad : side a = side b
  · refine ⟨fun x => if side x = side a then !c a b else c a b, ?_⟩
    intro x y hxy ⟨hdx, hdy⟩
    by_cases hs : side x = side y
    · rcases hdel x y hxy hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; simp at hdx
      · subst h1; subst h2; rw [hcs y x] at hdx; simp [hbad] at hdx
    · by_cases hxa : side x = side a
      · have hya : side y ≠ side a := by rwa [← hxa, ne_comm]
        simp only [hxa, ↓reduceIte, hya] at hdx hdy
        rw [← hdy] at hdx
        cases c a b <;> simp at hdx
      · have hya : side y = side a := by
          cases hx' : side x <;> cases hy' : side y <;> cases ha' : side a <;> simp_all
        simp only [hxa, ↓reduceIte, hya] at hdx hdy
        rw [← hdx] at hdy
        cases c a b <;> simp at hdy
  · refine ⟨side, ?_⟩
    intro x y hxy ⟨hdx, hdy⟩
    have hs : side x = side y := hdx.trans hdy.symm
    rcases hdel x y hxy hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbad hs
    · exact hbad hs.symm

private lemma core_link_not_del1 {n : ℕ} {C : SimpleGraph (Fin n)}
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : 0 < C.degree v) :
    ¬ ∃ (side : C.neighborSet v → Bool) (a b : C.neighborSet v),
        ∀ x y, (C.induce (C.neighborSet v)).Adj x y → side x = side y →
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  rintro ⟨side, a, b, hdel⟩
  obtain ⟨u, hvu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  have hlt : C.deleteIncidenceSet v < C := by
    refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
    intro hEq
    have himp : (C.deleteIncidenceSet v).Adj v u := by rwa [hEq]
    exact (SimpleGraph.deleteIncidenceSet_adj.mp himp).2.1 rfl
  obtain ⟨c, hc⟩ := hmin _ hlt
  obtain ⟨d, hd⟩ := del1_to_vertex_coloring (C.induce (C.neighborSet v)) side a b hdel
    (fun x y => c s(x.val, y.val)) (fun x y => by rw [Sym2.eq_swap])
  let c' : Sym2 (Fin n) → Bool := fun e =>
    if h : v ∈ e then
      if hu' : ∃ w : C.neighborSet v, e = s(v, w.val) then d hu'.choose else false
    else c e
  have hc'_star (w : C.neighborSet v) : c' s(v, w.val) = d w := by
    have hvmem : v ∈ s(v, w.val) := by simp
    have hex : ∃ z : C.neighborSet v, s(v, w.val) = s(v, z.val) := ⟨w, rfl⟩
    have huniq : hex.choose = w := by
      have heq := hex.choose_spec
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Subtype.ext h2.symm
      · have hw := w.property; rw [h2] at hw; exact (C.irrefl hw).elim
    simp only [c', hvmem, ↓reduceDIte, hex, huniq]
  have hc'_non (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v) : c' s(x, y) = c s(x, y) := by
    have hnv : v ∉ s(x, y) := by simp [hx.symm, hy.symm]
    simp [c', hnv]
  apply hbad
  refine ⟨c', fun t ht => ?_⟩
  by_cases hvt : v ∈ t
  · obtain ⟨x, hx, y, hy, hxy, hxv, hyv⟩ : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ x ≠ v ∧ y ≠ v := by
      have h2 : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.card_eq]
      obtain ⟨x, y, hxy, hEq⟩ := card_eq_two.mp h2
      have hx' : x ∈ t.erase v := by rw [hEq]; simp
      have hy' : y ∈ t.erase v := by rw [hEq]; simp
      exact ⟨x, mem_of_mem_erase hx', y, mem_of_mem_erase hy', hxy, ne_of_mem_erase hx', ne_of_mem_erase hy'⟩
    have hvx : C.Adj v x := ht.1 hvt hx hxv.symm
    have hvy : C.Adj v y := ht.1 hvt hy hyv.symm
    have hxyC : C.Adj x y := ht.1 hx hy hxy
    let x' : C.neighborSet v := ⟨x, hvx⟩
    let y' : C.neighborSet v := ⟨y, hvy⟩
    have hnd : ¬ (d x' = c s(x, y) ∧ d y' = c s(x, y)) := hd x' y' hxyC
    have hcx : c' s(v, x) = d x' := hc'_star x'
    have hcy : c' s(v, y) = d y' := hc'_star y'
    have hcxy : c' s(x, y) = c s(x, y) := hc'_non x y hxv hyv
    cases h0 : c s(x, y)
    · have hor : d x' = true ∨ d y' = true := by
        cases hx0 : d x' <;> cases hy0 : d y' <;> simp_all
      refine ⟨?_, ⟨x, hx, y, hy, hxy, by simp [hcxy, h0]⟩⟩
      rcases hor with hdx | hdy
      · exact ⟨v, hvt, x, hx, hxv.symm, by simp [hcx, hdx]⟩
      · exact ⟨v, hvt, y, hy, hyv.symm, by simp [hcy, hdy]⟩
    · have hor : d x' = false ∨ d y' = false := by
        cases hx0 : d x' <;> cases hy0 : d y' <;> simp_all
      refine ⟨⟨x, hx, y, hy, hxy, by simp [hcxy, h0]⟩, ?_⟩
      rcases hor with hdx | hdy
      · exact ⟨v, hvt, x, hx, hxv.symm, by simp [hcx, hdx]⟩
      · exact ⟨v, hvt, y, hy, hyv.symm, by simp [hcy, hdy]⟩
  · have ht' : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_, ht.card_eq⟩
      intro x hx y hy hxy
      refine SimpleGraph.deleteIncidenceSet_adj.mpr ⟨ht.1 hx hy hxy, ?_, ?_⟩
      · intro h; exact hvt (h ▸ hx)
      · intro h; exact hvt (h ▸ hy)
    obtain ⟨⟨x, hx, y, hy, hxy, hct⟩, ⟨u, hu, w, hw, huw, hcf⟩⟩ := hc t ht'
    have hxv : x ≠ v := fun h => hvt (h ▸ hx)
    have hyv : y ≠ v := fun h => hvt (h ▸ hy)
    have huv : u ≠ v := fun h => hvt (h ▸ hu)
    have hwv : w ≠ v := fun h => hvt (h ▸ hw)
    exact ⟨⟨x, hx, y, hy, hxy, by rw [hc'_non x y hxv hyv]; exact hct⟩,
           ⟨u, hu, w, hw, huw, by rw [hc'_non u w huv hwv]; exact hcf⟩⟩

private lemma link_tf {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4) (v : Fin n) :
    (C.induce (C.neighborSet v)).CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
  have h4 : C.IsNClique 4 ({v, x.val, y.val, z.val} : Finset (Fin n)) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first | exact (hab rfl).elim | exact x.property | exact x.property.symm | exact y.property | exact y.property.symm | exact z.property | exact z.property.symm | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [Subtype.val_injective.ne hyz.ne]
      · simp [Subtype.val_injective.ne hxy.ne, Subtype.val_injective.ne hxz.ne]
      · simp [x.property.ne, y.property.ne, z.property.ne]
  exact hC4 _ h4

private lemma link_degree_eq {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) (u : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
  classical
  let L := C.induce (C.neighborSet v)
  rw [← L.card_neighborFinset_eq_degree u]
  symm
  apply Finset.card_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp (mem_filter.mp hx).1⟩ : C.neighborSet v))
  · intro x hx
    exact (L.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro w hw
    exact ⟨w.val, mem_filter.mpr ⟨(C.mem_neighborFinset v w.val).mpr w.property,
      (L.mem_neighborFinset u w).mp hw⟩, Subtype.ext rfl⟩

private lemma link_degree_sum_eq {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) :
    (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u) =
      ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  classical
  calc (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u)
      = ∑ u : C.neighborSet v, ((C.neighborFinset v).filter (C.Adj u.val)).card :=
          sum_congr rfl (fun u _ => link_degree_eq C v u)
    _ = ∑ u ∈ (C.neighborFinset v).attach, ((C.neighborFinset v).filter (C.Adj u.val)).card := by
          refine Finset.sum_equiv (Equiv.subtypeEquivRight (fun x => (C.mem_neighborFinset v x).symm)) ?_ ?_
          · intro _; simp
          · intro _ _; rfl
    _ = _ := sum_attach (C.neighborFinset v) (fun u => ((C.neighborFinset v).filter (C.Adj u)).card)

private lemma core_deg_ge_eight {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : 0 < C.degree v) : 8 ≤ C.degree v := by
  by_contra! hlt
  obtain ⟨u, hvu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  have hcard : Fintype.card (C.neighborSet v) ≤ 7 := by
    rw [C.card_neighborSet_eq_degree]; omega
  exact core_link_not_del1 hbad hmin v hv
    (tf_card_le_seven_del1_bip (C.induce (C.neighborSet v)) (link_tf hC4 v) hcard ⟨⟨u, hvu⟩⟩)

private lemma core_tri_ge_ten {n : ℕ} {C : SimpleGraph (Fin n)} (hC4 : C.CliqueFree 4)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (v : Fin n) (hv : 0 < C.degree v) :
    20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  by_contra! hlt
  obtain ⟨u, hvu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  have heven : Even (∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  rw [link_degree_sum_eq C v] at heven
  obtain ⟨k, hk⟩ := heven
  have hle18 : ∑ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u ≤ 18 := by
    rw [link_degree_sum_eq C v]; omega
  exact core_link_not_del1 hbad hmin v hv
    (tf_le_nine_edges_del1_bip (C.induce (C.neighborSet v)) (link_tf hC4 v) hle18 ⟨⟨u, hvu⟩⟩)


private lemma has_both_signs_rat {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

private theorem seymour_incident_rank {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D)
    (A : Finset (Fin n)) :
    (C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)).card ≤
      ((C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)).card := by
  classical
  let Sel := C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
  let Hit := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
  let E := {e : Sym2 (Fin n) // e ∈ Sel}
  let T := {t : Finset (Fin n) // t ∈ Hit}
  let pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
  let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ Sel)
  let Lmap : (E → ℚ) →ₗ[ℚ] (T → ℚ) := {
    toFun := fun f t => ∑ i ∈ row t, f i
    map_add' := by intros; ext; simp [sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_sum] }
  have hker : ∀ z : E → ℚ, Lmap z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e0, he0⟩ : ∃ e0 : E, z e0 ≠ 0 := by
      by_contra! all; exact hne (funext all)
    have he0C : e0.val ∈ C.edgeSet := C.mem_edgeFinset.mp (mem_filter.mp e0.property).1
    obtain ⟨c, hc⟩ := core_delete_edge_col hmin he0C
    let zExt : Sym2 (Fin n) → ℚ := fun e => if h : e ∈ Sel then z ⟨e, h⟩ else 0
    let c' : Sym2 (Fin n) → Bool := fun e => if zExt e = 0 then c e else decide (0 < zExt e)
    apply hbad
    refine ⟨c', fun t ht => ?_⟩
    by_cases hall0 : ∀ e ∈ pairs t, zExt e = 0
    · have ht' : (C.deleteEdges {e0.val}).IsNClique 3 t := by
        refine ⟨?_, ht.card_eq⟩
        intro x hx y hy hxy
        refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
        intro hEq
        change s(x, y) = e0.val at hEq
        have hmem : e0.val ∈ pairs t := by
          rw [← hEq]; exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, by simp [hxy]⟩
        have hz0 := hall0 e0.val hmem
        simp [zExt, e0.property] at hz0
        exact he0 hz0
      obtain ⟨⟨x, hx, y, hy, hxy, hct⟩, ⟨u, hu, w, hw, huw, hcf⟩⟩ := hc t ht'
      have h1 : zExt s(x, y) = 0 :=
        hall0 s(x, y) (mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, by simp [hxy]⟩)
      have h2 : zExt s(u, w) = 0 :=
        hall0 s(u, w) (mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hu, hw⟩, by simp [huw]⟩)
      exact ⟨⟨x, hx, y, hy, hxy, by simp [c', h1, hct]⟩,
             ⟨u, hu, w, hw, huw, by simp [c', h2, hcf]⟩⟩
    · push Not at hall0
      obtain ⟨e1, he1p, he1nz⟩ := hall0
      have he1Sel : e1 ∈ Sel := by
        by_contra hns; simp [zExt, hns] at he1nz
      obtain ⟨a1, ha1A, ha1e1⟩ := (mem_filter.mp he1Sel).2
      have ha1t : a1 ∈ t := by
        induction e1 using Sym2.inductionOn with
        | _ x y =>
          have hp := (mem_filter.mp he1p).1
          obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hp
          rcases Sym2.mem_iff.mp ha1e1 with rfl | rfl <;> assumption
      have htHit : t ∈ Hit :=
        mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ht, not_disjoint_iff.mpr ⟨a1, ha1t, ha1A⟩⟩
      have hsum0 : ∑ e ∈ pairs t, zExt e = 0 := by
        have hrow0 : ∑ i ∈ row ⟨t, htHit⟩, z i = 0 := congrFun hz ⟨t, htHit⟩
        have hsplit : ∑ e ∈ pairs t, zExt e = ∑ e ∈ (pairs t).filter (· ∈ Sel), zExt e := by
          symm
          apply sum_subset (filter_subset _ _)
          intro e _ hne
          have hns : e ∉ Sel := fun hs => hne (mem_filter.mpr ⟨‹_›, hs⟩)
          simp [zExt, hns]
        rw [hsplit]
        calc (∑ e ∈ (pairs t).filter (· ∈ Sel), zExt e)
            = ∑ i ∈ row ⟨t, htHit⟩, z i := by
                refine sum_bij (fun e he => ⟨e, (mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
                · intro e he; exact mem_subtype.mpr (mem_filter.mp he).1
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro i hi; exact ⟨i.val, mem_filter.mpr ⟨mem_subtype.mp hi, i.property⟩, Subtype.ext rfl⟩
                · intro e he; simp [zExt, (mem_filter.mp he).2]
          _ = 0 := hrow0
      obtain ⟨⟨ePos, hePos, hPos⟩, ⟨eNeg, heNeg, hNeg⟩⟩ :=
        has_both_signs_rat (pairs t) zExt hsum0 ⟨e1, he1p, he1nz⟩
      constructor
      · induction ePos using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨hxyM, hnd⟩ := mem_filter.mp hePos
          obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hxyM
          have hxy : x ≠ y := by simpa using hnd
          exact ⟨x, hx, y, hy, hxy, by simp [c', hPos.ne', hPos]⟩
      · induction eNeg using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨hxyM, hnd⟩ := mem_filter.mp heNeg
          obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hxyM
          have hxy : x ≠ y := by simpa using hnd
          exact ⟨x, hx, y, hy, hxy, by simp [c', hNeg.ne, hNeg.not_gt]⟩
  have hinj : Function.Injective Lmap := fun x y hxy =>
    sub_eq_zero.mp (hker (x - y) (by simp [map_sub, hxy]))
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi, E, T, Fintype.card_coe] using hfin

private lemma link_sum_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  classical
  have h1 (v : Fin n) :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    let T := (C.cliqueFinset 3).filter (fun t => v ∈ t)
    let P := (C.neighborFinset v).biUnion fun u =>
      ((C.neighborFinset v).filter (C.Adj u)).image (fun w => (u, w))
    have hPcard : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [card_biUnion]
      · refine sum_congr rfl fun u _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro u _ w _ huw
        refine disjoint_left.mpr fun p hp1 hp2 => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := mem_image.mp hp2
        exact huw (Prod.mk.inj hEq).1.symm
    rw [← hPcard]
    have hfib : ∀ t ∈ T, (P.filter fun p => ({v, p.1, p.2} : Finset (Fin n)) = t).card = 2 := by
      intro t ht
      obtain ⟨htC, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp htC
      have h2 : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨x, y, hxy, hEq⟩ := card_eq_two.mp h2
      have hx' : x ∈ t.erase v := by rw [hEq]; simp
      have hy' : y ∈ t.erase v := by rw [hEq]; simp
      have hxt : x ∈ t := mem_of_mem_erase hx'
      have hyt : y ∈ t := mem_of_mem_erase hy'
      have hxv : x ≠ v := ne_of_mem_erase hx'
      have hyv : y ≠ v := ne_of_mem_erase hy'
      have hvx : C.Adj v x := hcl.1 hvt hxt hxv.symm
      have hvy : C.Adj v y := hcl.1 hvt hyt hyv.symm
      have hxyC : C.Adj x y := hcl.1 hxt hyt hxy
      have htEq : t = {v, x, y} := by rw [← insert_erase hvt, hEq]
      have hset : P.filter (fun p => ({v, p.1, p.2} : Finset (Fin n)) = t) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hp, hte⟩
          obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hp
          obtain ⟨w, hw', hEqp⟩ := mem_image.mp hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqp
          have hav : u ≠ v := ((C.mem_neighborFinset v u).mp hu).ne.symm
          have hbv : w ≠ v := ((C.mem_neighborFinset v w).mp (mem_filter.mp hw').1).ne.symm
          have hab : u ≠ w := (mem_filter.mp hw').2.ne
          have hau : u ∈ t := by rw [← hte]; simp
          have hbw : w ∈ t := by rw [← hte]; simp
          have hu2 : u ∈ t.erase v := mem_erase.mpr ⟨hav, hau⟩
          have hw2 : w ∈ t.erase v := mem_erase.mpr ⟨hbv, hbw⟩
          rw [hEq] at hu2 hw2
          simp only [mem_insert, mem_singleton] at hu2 hw2
          rcases hu2 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab rfl).elim
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h1, h2]
            refine ⟨mem_biUnion.mpr ⟨x, (C.mem_neighborFinset v x).mpr hvx,
              mem_image.mpr ⟨y, mem_filter.mpr ⟨(C.mem_neighborFinset v y).mpr hvy, hxyC⟩, rfl⟩⟩, htEq.symm⟩
          · rw [h1, h2]
            refine ⟨mem_biUnion.mpr ⟨y, (C.mem_neighborFinset v y).mpr hvy,
              mem_image.mpr ⟨x, mem_filter.mpr ⟨(C.mem_neighborFinset v x).mpr hvx, hxyC.symm⟩, rfl⟩⟩, ?_⟩
            rw [htEq]; ext z; simp [or_comm]
      rw [hset, card_pair (fun h => hxy (Prod.mk.inj h).1)]
    have hmap : ∀ p ∈ P, ({v, p.1, p.2} : Finset (Fin n)) ∈ T := by
      intro p hp
      obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hp
      obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
      have hvu : C.Adj v u := (C.mem_neighborFinset v u).mp hu
      have hvw : C.Adj v w := (C.mem_neighborFinset v w).mp (mem_filter.mp hw').1
      have huw : C.Adj u w := (mem_filter.mp hw').2
      exact mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩), by simp⟩
    have hcnt := Finset.card_eq_sum_card_fiberwise hmap
    rw [hcnt, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) = 3 * (C.cliqueFinset 3).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc (∑ t ∈ C.cliqueFinset 3, ∑ v : Fin n, if v ∈ t then (1 : ℕ) else 0)
        = ∑ t ∈ C.cliqueFinset 3, t.card := sum_congr rfl fun t _ => by rw [← sum_filter]; simp
      _ = ∑ t ∈ C.cliqueFinset 3, 3 := sum_congr rfl fun t ht => (C.mem_cliqueFinset_iff.mp ht).2
      _ = 3 * (C.cliqueFinset 3).card := by simp [mul_comm]
  calc (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card)
      = ∑ v : Fin n, 2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := sum_congr rfl fun v _ => h1 v
    _ = 2 * ∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by rw [← mul_sum]
    _ = 6 * (C.cliqueFinset 3).card := by rw [h2]; ring

private lemma seymour_global_sum {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin n), D < C → TriCol D) :
    3 * (∑ v : Fin n, C.degree v) ≤
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  classical
  have hrank := seymour_incident_rank C hbad hmin univ
  have hsel : C.edgeFinset.filter (fun e => ∃ a ∈ (univ : Finset (Fin n)), a ∈ e) = C.edgeFinset := by
    refine filter_true_of_mem fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x, mem_univ x, by simp⟩
  have hhit : (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t (univ : Finset (Fin n))) = C.cliqueFinset 3 := by
    refine filter_true_of_mem fun t ht => ?_
    have hpos : 0 < t.card := by have := (C.mem_cliqueFinset_iff.mp ht).2; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact not_disjoint_iff.mpr ⟨x, hx, mem_univ x⟩
  rw [hsel, hhit] at hrank
  rw [C.sum_degrees_eq_twice_card_edges, link_sum_eq_six_tri]
  omega


private lemma neighborFinset_free {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n)
    (T : Finset (Fin n)) (hT : T ⊆ G.neighborFinset a) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ T) := by
  intro K hK hKT
  have hcl : G.IsClique (↑(insert a K) : Set (Fin n)) := by
    rw [coe_insert]
    apply hK.1.1.insert
    intro x hx _
    exact (G.mem_neighborFinset a x).mp (hT (hKT hx))
  have haK : a ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
  exact G.notMem_neighborFinset_self a (hT (hKT haK))

private lemma insert_free_of_indep_nonlone {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n)
    (T : Finset (Fin n)) (hT : T ⊆ G.neighborFinset a) (x : Fin n) (hxT : x ∉ T)
    (hind : ∀ u ∈ T.filter (G.Adj x), ∀ v ∈ T.filter (G.Adj x), ¬ G.Adj u v)
    (hnl : ∀ u ∈ T.filter (G.Adj x), ∃ z, G.Adj x z ∧ G.Adj u z) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ insert x T) := by
  intro K hK hKsub
  by_cases hxK : x ∈ K
  · have hpos : 0 < (K.erase x).card := by rw [card_erase_of_mem hxK]; have := hK.2; omega
    obtain ⟨u, huE⟩ := card_pos.mp hpos
    have huK : u ∈ K := mem_of_mem_erase huE
    have hux : u ≠ x := ne_of_mem_erase huE
    have huT : u ∈ T := (mem_insert.mp (hKsub huK)).resolve_left hux
    have hxu : G.Adj x u := hK.1.1 hxK huK hux.symm
    have huM : u ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨huT, hxu⟩
    by_cases hK3 : 3 ≤ K.card
    · have hpos2 : 0 < ((K.erase x).erase u).card := by
        rw [card_erase_of_mem huE, card_erase_of_mem hxK]; omega
      obtain ⟨v, hvE⟩ := card_pos.mp hpos2
      have hvK : v ∈ K := mem_of_mem_erase (mem_of_mem_erase hvE)
      have hvu : v ≠ u := ne_of_mem_erase hvE
      have hvx : v ≠ x := ne_of_mem_erase (mem_of_mem_erase hvE)
      have hvT : v ∈ T := (mem_insert.mp (hKsub hvK)).resolve_left hvx
      have hvM : v ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hvT, hK.1.1 hxK hvK hvx.symm⟩
      exact hind u huM v hvM (hK.1.1 huK hvK hvu.symm)
    · have hKeq : K = {x, u} := by
        apply (eq_of_subset_of_card_le _ _).symm
        · intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · rw [card_pair hux.symm]; omega
      obtain ⟨z, hxz, huz⟩ := hnl u huM
      have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro y hy _
        have : y = x ∨ y = u := by simpa [hKeq] using hy
        exact this.elim (fun h => h ▸ hxz.symm) (fun h => h ▸ huz.symm)
      have hzK : z ∈ K := hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
      have : z = x ∨ z = u := by simpa [hKeq] using hzK
      exact this.elim hxz.ne.symm huz.ne.symm
  · apply neighborFinset_free G a T hT K hK
    intro y hy
    exact (mem_insert.mp (hKsub hy)).resolve_left (fun h => hxK (h ▸ hy))

private lemma pivot_cost_lower_12 {n : ℕ} (G : SimpleGraph (Fin n)) (hG4 : G.CliqueFree 4)
    (hnofree13 : ¬ ∃ B : Finset (Fin n), 13 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B))
    (a : Fin n) (ha12 : G.degree a = 12) :
    let S := G.neighborFinset a
    let X := (univ \ S).erase a
    let lone (u x : Fin n) : Prop := G.Adj u x ∧ ¬ ∃ z, G.Adj u z ∧ G.Adj x z
    let cost (x : Fin n) : ℕ := (S.filter (G.Adj x)).card + (S.filter (fun u => lone u x)).card
    4 * X.card ≤ 24 + ∑ x ∈ X, cost x := by
  classical
  intro S X lone cost
  have hScard : S.card = 12 := by simpa [S, G.card_neighborFinset_eq_degree] using ha12
  have haS : a ∉ S := G.notMem_neighborFinset_self a
  have hXnotS : ∀ x ∈ X, x ∉ S := fun x hx => (mem_sdiff.mp (mem_of_mem_erase hx)).2
  have hXnea : ∀ x ∈ X, x ≠ a := fun x hx => ne_of_mem_erase hx
  let FreeAt (u x : Fin n) : Prop :=
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ insert x (S.erase u))
  let F (u : Fin n) : Finset (Fin n) := X.filter (FreeAt u)
  -- Every x ∈ F u must be adjacent to u (else insert x S is free of size 13!)
  have hF_adj : ∀ u ∈ S, ∀ x ∈ F u, G.Adj u x := by
    intro u hu x hx
    obtain ⟨hxX, hxFree⟩ := mem_filter.mp hx
    by_contra hnot
    apply hnofree13
    refine ⟨insert x S, by rw [card_insert_of_notMem (hXnotS x hxX), hScard], ?_⟩
    intro K hK hKsub
    by_cases huK : u ∈ K
    · by_cases hxK : x ∈ K
      · exact hnot (hK.1.1 huK hxK (fun h => hXnotS x hxX (h ▸ hu)))
      · apply neighborFinset_free G a S Subset.rfl K hK
        intro y hy
        exact (mem_insert.mp (hKsub hy)).resolve_left (fun h => hxK (h ▸ hy))
    · apply hxFree K hK
      intro y hy
      rcases mem_insert.mp (hKsub hy) with rfl | hyS
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => huK (h ▸ hy), hyS⟩)
  -- Any two distinct vertices in F u must be adjacent (else insert x (insert y (S.erase u)) is free of size 13!)
  have hF_clique : ∀ u ∈ S, ∀ x ∈ F u, ∀ y ∈ F u, x ≠ y → G.Adj x y := by
    intro u hu x hx y hy hxy
    obtain ⟨hxX, hxFree⟩ := mem_filter.mp hx
    obtain ⟨hyX, hyFree⟩ := mem_filter.mp hy
    by_contra hnot
    apply hnofree13
    have hxE : x ∉ S.erase u := fun h => hXnotS x hxX (mem_of_mem_erase h)
    have hyE : y ∉ S.erase u := fun h => hXnotS y hyX (mem_of_mem_erase h)
    have hxins : x ∉ insert y (S.erase u) := by simp [hxy, hxE]
    have hcard13 : (insert x (insert y (S.erase u))).card = 13 := by
      rw [card_insert_of_notMem hxins, card_insert_of_notMem hyE, card_erase_of_mem hu, hScard]
    refine ⟨insert x (insert y (S.erase u)), by omega, ?_⟩
    intro K hK hKsub
    by_cases hxK : x ∈ K
    · have hyK : y ∉ K := fun hyK => hnot (hK.1.1 hxK hyK hxy)
      apply hxFree K hK
      intro z hz
      rcases mem_insert.mp (hKsub hz) with rfl | hz1
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hz1 with rfl | hz2
        · exact (hyK hz).elim
        · exact mem_insert_of_mem hz2
    · apply hyFree K hK
      intro z hz
      exact (mem_insert.mp (hKsub hz)).resolve_left (fun h => hxK (h ▸ hz))
  -- Hence (F u).card ≤ 2
  have hF_le2 : ∀ u ∈ S, (F u).card ≤ 2 := by
    intro u hu
    by_contra! h3
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (by omega : 3 ≤ (F u).card)
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := card_eq_three.mp hTcard
    have hxF : x ∈ F u := hTsub (by rw [hTeq]; simp)
    have hyF : y ∈ F u := hTsub (by rw [hTeq]; simp)
    have hzF : z ∈ F u := hTsub (by rw [hTeq]; simp)
    have hux := hF_adj u hu x hxF
    have huy := hF_adj u hu y hyF
    have huz := hF_adj u hu z hzF
    have hxyA := hF_clique u hu x hxF y hyF hxy
    have hxzA := hF_clique u hu x hxF z hzF hxz
    have hyzA := hF_clique u hu y hyF z hzF hyz
    apply hG4 ({u, x, y, z} : Finset (Fin n))
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      simp only [mem_coe, mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      all_goals first | exact (hij rfl).elim | exact hux | exact hux.symm | exact huy | exact huy.symm | exact huz | exact huz.symm | exact hxyA | exact hxyA.symm | exact hxzA | exact hxzA.symm | exact hyzA | exact hyzA.symm
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hyz]
      · simp [hxy, hxz]
      · simp [hux.ne, huy.ne, huz.ne]
  -- If x ∈ F u has lone u x, then F u = {x}
  have hF_lone_eq : ∀ u ∈ S, ∀ x ∈ F u, lone u x → F u = {x} := by
    intro u hu x hx hlx
    ext y
    simp only [mem_singleton]
    constructor
    · intro hy
      by_contra hyx
      have hxyA := hF_clique u hu x hx y hy (Ne.symm hyx)
      have huyA := hF_adj u hu y hy
      exact hlx.2 ⟨y, huyA, hxyA⟩
    · rintro rfl; exact hx
  -- Charge function ch(u, x)
  let ch (u x : Fin n) : ℕ := if x ∈ F u then (if lone u x then 2 else 1) else 0
  have hrow : ∀ u ∈ S, ∑ x ∈ X, ch u x ≤ 2 := by
    intro u hu
    by_cases hex : ∃ x ∈ F u, lone u x
    · obtain ⟨x, hxF, hlx⟩ := hex
      have hFeq := hF_lone_eq u hu x hxF hlx
      have hsub : ∑ y ∈ X, ch u y = ch u x := by
        refine sum_eq_single x ?_ ?_
        · intro y _ hyx
          have hynF : y ∉ F u := by rw [hFeq, mem_singleton]; exact hyx
          simp only [ch, hynF, ↓reduceIte]
        · intro hxX; exact (hxX (mem_filter.mp hxF).1).elim
      rw [hsub]; simp only [ch, hxF, hlx, ↓reduceIte]; omega
    · push Not at hex
      have hpt : ∀ y ∈ X, ch u y = if y ∈ F u then 1 else 0 := by
        intro y _
        by_cases hyF : y ∈ F u
        · simp only [ch, hyF, hex y hyF, ↓reduceIte]
        · simp only [ch, hyF, ↓reduceIte]
      calc (∑ y ∈ X, ch u y) = ∑ y ∈ X, (if y ∈ F u then (1 : ℕ) else 0) := sum_congr rfl hpt
        _ = (X.filter (· ∈ F u)).card := by rw [card_filter]
        _ = (F u).card := by congr 1; ext y; simp [F]
        _ ≤ 2 := hF_le2 u hu
  have hcol : ∀ x ∈ X, 4 - cost x ≤ ∑ u ∈ S, ch u x := by
    intro x hxX
    let M := S.filter (G.Adj x)
    let Lx := S.filter (fun u => lone u x)
    have hLxsub : Lx ⊆ M := fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.1.symm⟩
    by_cases hcost4 : 4 ≤ cost x
    · omega
    by_cases hLne : Lx.Nonempty
    · obtain ⟨u, huL⟩ := hLne
      have huS : u ∈ S := (mem_filter.mp huL).1
      have hlu : lone u x := (mem_filter.mp huL).2
      have hMle2 : M.card ≤ 2 := by
        have hLpos : 1 ≤ Lx.card := card_pos.mpr ⟨u, huL⟩
        change ¬ (4 ≤ M.card + Lx.card) at hcost4
        omega
      have hLxle1 : Lx.card = 1 := by
        have hLpos : 1 ≤ Lx.card := card_pos.mpr ⟨u, huL⟩
        have hMgeL : Lx.card ≤ M.card := card_le_card hLxsub
        change ¬ (4 ≤ M.card + Lx.card) at hcost4
        omega
      have hFmem : x ∈ F u := by
        refine mem_filter.mpr ⟨hxX, ?_⟩
        apply insert_free_of_indep_nonlone G a (S.erase u) (erase_subset u S) x
          (fun h => hXnotS x hxX (mem_of_mem_erase h))
        · intro v hv w hw hvw
          have hvM : v ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
          have hwM : w ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
          have hvu : v ≠ u := ne_of_mem_erase (mem_filter.mp hv).1
          have hwu : w ≠ u := ne_of_mem_erase (mem_filter.mp hw).1
          have hsub3 : ({u, v, w} : Finset (Fin n)) ⊆ M := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hLxsub huL
            · exact hvM
            · exact hwM
          have hc3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem, card_pair hvw.ne]
            simp [hvu.symm, hwu.symm]
          have := card_le_card hsub3
          omega
        · intro v hv
          have hvS : v ∈ S := mem_of_mem_erase (mem_filter.mp hv).1
          have hvu : v ≠ u := ne_of_mem_erase (mem_filter.mp hv).1
          have hxv : G.Adj x v := (mem_filter.mp hv).2
          by_contra hno
          have hvL : v ∈ Lx := mem_filter.mpr ⟨hvS, hxv.symm, fun ⟨z, h1, h2⟩ => hno ⟨z, h2, h1⟩⟩
          have hEq := card_le_one_iff.mp (by omega : Lx.card ≤ 1) hvL huL
          exact hvu hEq
      have hsingle : ch u x ≤ ∑ w ∈ S, ch w x :=
        single_le_sum (f := fun w => ch w x) (fun _ _ => Nat.zero_le _) huS
      have hch2 : ch u x = 2 := by simp only [ch, hFmem, hlu, ↓reduceIte]
      have hcost2 : 2 ≤ cost x := by
        have hLpos : 1 ≤ Lx.card := card_pos.mpr ⟨u, huL⟩
        have hMgeL : Lx.card ≤ M.card := card_le_card hLxsub
        change 2 ≤ M.card + Lx.card; omega
      exact (show 4 - cost x ≤ 2 by omega).trans (hch2 ▸ hsingle)
    · rw [not_nonempty_iff_eq_empty] at hLne
      have hnlM : ∀ u ∈ M, ∃ z, G.Adj x z ∧ G.Adj u z := by
        intro u huM
        by_contra hno
        have : u ∈ Lx := mem_filter.mpr ⟨(mem_filter.mp huM).1, (mem_filter.mp huM).2.symm,
          fun ⟨z, h1, h2⟩ => hno ⟨z, h2, h1⟩⟩
        rw [hLne] at this; exact notMem_empty _ this
      have hcost_eq : cost x = M.card := by change M.card + Lx.card = M.card; simp [hLne]
      -- M cannot be independent (else insert x S is a free 13-set!)
      have hex_edge : ∃ u ∈ M, ∃ v ∈ M, G.Adj u v := by
        by_contra! hind
        apply hnofree13
        refine ⟨insert x S, by rw [card_insert_of_notMem (hXnotS x hxX), hScard], ?_⟩
        exact insert_free_of_indep_nonlone G a S Subset.rfl x (hXnotS x hxX) hind hnlM
      obtain ⟨u, huM, v, hvM, huv⟩ := hex_edge
      have huS : u ∈ S := (mem_filter.mp huM).1
      have hvS : v ∈ S := (mem_filter.mp hvM).1
      have hMle3 : M.card ≤ 3 := by omega
      have hMge2 : 2 ≤ M.card := by
        have hsub2 : ({u, v} : Finset (Fin n)) ⊆ M := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        simpa [card_pair huv.ne] using card_le_card hsub2
      by_cases hM2 : M.card = 2
      · have hMeq : M = {u, v} := by
          apply (eq_of_subset_of_card_le _ _).symm
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [card_pair huv.ne]; omega
        have hFu : x ∈ F u := by
          refine mem_filter.mpr ⟨hxX, ?_⟩
          apply insert_free_of_indep_nonlone G a (S.erase u) (erase_subset u S) x
            (fun h => hXnotS x hxX (mem_of_mem_erase h))
          · intro y hy z hz hyz
            have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
            have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
            have hyu : y ≠ u := ne_of_mem_erase (mem_filter.mp hy).1
            have hzu : z ≠ u := ne_of_mem_erase (mem_filter.mp hz).1
            rw [hMeq] at hyM hzM
            simp only [mem_insert, mem_singleton] at hyM hzM
            have hyv : y = v := hyM.resolve_left hyu
            have hzv : z = v := hzM.resolve_left hzu
            subst hyv; subst hzv; exact G.irrefl hyz
          · intro y hy
            exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
        have hFv : x ∈ F v := by
          refine mem_filter.mpr ⟨hxX, ?_⟩
          apply insert_free_of_indep_nonlone G a (S.erase v) (erase_subset v S) x
            (fun h => hXnotS x hxX (mem_of_mem_erase h))
          · intro y hy z hz hyz
            have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
            have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
            have hyv : y ≠ v := ne_of_mem_erase (mem_filter.mp hy).1
            have hzv : z ≠ v := ne_of_mem_erase (mem_filter.mp hz).1
            rw [hMeq] at hyM hzM
            simp only [mem_insert, mem_singleton] at hyM hzM
            have hyu : y = u := hyM.resolve_right hyv
            have hzu : z = u := hzM.resolve_right hzv
            subst hyu; subst hzu; exact G.irrefl hyz
          · intro y hy
            exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
        have hchu : 1 ≤ ch u x := by simp only [ch, hFu, ↓reduceIte]; split_ifs <;> omega
        have hchv : 1 ≤ ch v x := by simp only [ch, hFv, ↓reduceIte]; split_ifs <;> omega
        have hsub2 : ({u, v} : Finset (Fin n)) ⊆ S := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => ch z x) hsub2 (fun _ _ _ => Nat.zero_le _)
        rw [sum_pair huv.ne] at hle
        omega
      · have hM3 : M.card = 3 := by omega
        have hsub2 : ({u, v} : Finset (Fin n)) ⊆ M := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc1 : (M \ {u, v}).card = 1 := by
          rw [card_sdiff_of_subset hsub2, card_pair huv.ne, hM3]
        obtain ⟨w, hwEq⟩ := card_eq_one.mp hc1
        have hwMem : w ∈ M \ {u, v} := by rw [hwEq]; exact mem_singleton_self w
        obtain ⟨hwM, hwN⟩ := mem_sdiff.mp hwMem
        have hwu : w ≠ u := fun h => hwN (by simp [h])
        have hwv : w ≠ v := fun h => hwN (by simp [h])
        have hMeq : M = {u, v, w} := by
          apply (eq_of_subset_of_card_le _ _).symm
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · rw [card_insert_of_notMem, card_pair hwv.symm]; · omega
            · simp [huv.ne, hwu.symm]
        -- Since M ⊆ N_G(x) is triangle-free, ¬ (G.Adj u w ∧ G.Adj v w)
        have hnot_both : ¬ G.Adj v w ∨ ¬ G.Adj u w := by
          by_contra! hboth
          have hxu := (mem_filter.mp huM).2
          have hxv := (mem_filter.mp hvM).2
          have hxw := (mem_filter.mp hwM).2
          apply hG4 ({x, u, v, w} : Finset (Fin n))
          refine ⟨?_, ?_⟩
          · intro i hi j hj hij
            simp only [mem_coe, mem_insert, mem_singleton] at hi hj
            rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
            all_goals first | exact (hij rfl).elim | exact hxu | exact hxu.symm | exact hxv | exact hxv.symm | exact hxw | exact hxw.symm | exact huv | exact huv.symm | exact hboth.1 | exact hboth.1.symm | exact hboth.2 | exact hboth.2.symm
          · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hwv.symm]
            · simp [huv.ne, hwu.symm]
            · simp [hxu.ne, hxv.ne, hxw.ne]
        rcases hnot_both with hnv | hnu
        · have hFu : x ∈ F u := by
            refine mem_filter.mpr ⟨hxX, ?_⟩
            apply insert_free_of_indep_nonlone G a (S.erase u) (erase_subset u S) x
              (fun h => hXnotS x hxX (mem_of_mem_erase h))
            · intro y hy z hz hyz
              have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
              have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
              have hyu : y ≠ u := ne_of_mem_erase (mem_filter.mp hy).1
              have hzu : z ≠ u := ne_of_mem_erase (mem_filter.mp hz).1
              rw [hMeq] at hyM hzM
              simp only [mem_insert, mem_singleton] at hyM hzM
              rcases hyM.resolve_left hyu with rfl | rfl <;> rcases hzM.resolve_left hzu with rfl | rfl
              · exact G.irrefl hyz
              · exact hnv hyz
              · exact hnv hyz.symm
              · exact G.irrefl hyz
            · intro y hy
              exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
          have hchu : 1 ≤ ch u x := by simp only [ch, hFu, ↓reduceIte]; split_ifs <;> omega
          have hle := single_le_sum (f := fun z => ch z x) (fun _ _ => Nat.zero_le _) huS
          omega
        · have hFv : x ∈ F v := by
            refine mem_filter.mpr ⟨hxX, ?_⟩
            apply insert_free_of_indep_nonlone G a (S.erase v) (erase_subset v S) x
              (fun h => hXnotS x hxX (mem_of_mem_erase h))
            · intro y hy z hz hyz
              have hyM : y ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
              have hzM : z ∈ M := mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
              have hyv : y ≠ v := ne_of_mem_erase (mem_filter.mp hy).1
              have hzv : z ≠ v := ne_of_mem_erase (mem_filter.mp hz).1
              rw [hMeq] at hyM hzM
              simp only [mem_insert, mem_singleton] at hyM hzM
              have hy' : y = u ∨ y = w := by rcases hyM with rfl | rfl | rfl; exact Or.inl rfl; exact (hyv rfl).elim; exact Or.inr rfl
              have hz' : z = u ∨ z = w := by rcases hzM with rfl | rfl | rfl; exact Or.inl rfl; exact (hzv rfl).elim; exact Or.inr rfl
              rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl
              · exact G.irrefl hyz
              · exact hnu hyz
              · exact hnu hyz.symm
              · exact G.irrefl hyz
            · intro y hy
              exact hnlM y (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
          have hchv : 1 ≤ ch v x := by simp only [ch, hFv, ↓reduceIte]; split_ifs <;> omega
          have hle := single_le_sum (f := fun z => ch z x) (fun _ _ => Nat.zero_le _) hvS
          omega
  -- Double counting sum of ch
  have hdef : ∑ x ∈ X, (4 - cost x) ≤ 24 := by
    calc (∑ x ∈ X, (4 - cost x))
        ≤ ∑ x ∈ X, ∑ u ∈ S, ch u x := sum_le_sum hcol
      _ = ∑ u ∈ S, ∑ x ∈ X, ch u x := sum_comm
      _ ≤ ∑ _u ∈ S, 2 := sum_le_sum hrow
      _ = 24 := by simp [hScard]
  have h4X : 4 * X.card ≤ (∑ x ∈ X, cost x) + ∑ x ∈ X, (4 - cost x) := by
    rw [← sum_add_distrib]
    calc 4 * X.card = ∑ _x ∈ X, 4 := by simp [mul_comm]
      _ ≤ ∑ x ∈ X, (cost x + (4 - cost x)) := sum_le_sum fun x _ => by omega
  omega

private lemma cost_upper_loss13_strong {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hcommon2 : ∀ x y, C.Adj x y → 2 ≤ (C.neighborFinset x ∩ C.neighborFinset y).card)
    (a : Fin n) (ha12 : G.degree a = 12) :
    let S := G.neighborFinset a
    let X := (univ \ S).erase a
    let lone (u x : Fin n) : Prop := G.Adj u x ∧ ¬ ∃ z, G.Adj u z ∧ G.Adj x z
    let cost (x : Fin n) : ℕ := (S.filter (G.Adj x)).card + (S.filter (fun u => lone u x)).card
    (∑ x ∈ X, cost x) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 264 := by
  classical
  intro S X lone cost
  have hScard : S.card = 12 := by simpa [S, G.card_neighborFinset_eq_degree] using ha12
  have hNCsub : C.neighborFinset a ⊆ S := fun u hu =>
    (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
  -- Swap sum of cost(x) over X into sum over u ∈ S
  have hswap : (∑ x ∈ X, cost x) =
      ∑ u ∈ S, ((X.filter (G.Adj u)).card + (X.filter (lone u)).card) := by
    have h1 : (∑ x ∈ X, (S.filter (G.Adj x)).card) = ∑ u ∈ S, (X.filter (G.Adj u)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
    have h2 : (∑ x ∈ X, (S.filter (fun u => lone u x)).card) = ∑ u ∈ S, (X.filter (lone u)).card := by
      simp_rw [card_filter]
      exact sum_comm
    calc (∑ x ∈ X, cost x)
        = (∑ x ∈ X, (S.filter (G.Adj x)).card) + (∑ x ∈ X, (S.filter (fun u => lone u x)).card) :=
            sum_add_distrib
      _ = (∑ u ∈ S, (X.filter (G.Adj u)).card) + (∑ u ∈ S, (X.filter (lone u)).card) := by rw [h1, h2]
      _ = _ := sum_add_distrib.symm
  -- Partition of G.neighborFinset u for any u ∈ S: {a}, S ∩ N_G(u), X ∩ N_G(u)
  have hpart_G (u : Fin n) (hu : u ∈ S) :
      1 + (S.filter (G.Adj u)).card + (X.filter (G.Adj u)).card = G.degree u := by
    have hua : G.Adj u a := ((G.mem_neighborFinset a u).mp hu).symm
    have haN : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
    have hEq : G.neighborFinset u = insert a (S.filter (G.Adj u) ∪ X.filter (G.Adj u)) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_union, mem_filter, X]
      constructor
      · intro huz
        by_cases hza : z = a
        · exact Or.inl hza
        · by_cases hzS : z ∈ S
          · exact Or.inr (Or.inl ⟨hzS, huz⟩)
          · exact Or.inr (Or.inr ⟨mem_erase.mpr ⟨hza, mem_sdiff.mpr ⟨mem_univ _, hzS⟩⟩, huz⟩)
      · rintro (rfl | ⟨_, huz⟩ | ⟨_, huz⟩)
        · exact hua
        · exact huz
        · exact huz
    have hdisSX : Disjoint (S.filter (G.Adj u)) (X.filter (G.Adj u)) :=
      disjoint_left.mpr fun z hz1 hz2 =>
        (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hz2).1)).2 (mem_filter.mp hz1).1
    have haNot : a ∉ S.filter (G.Adj u) ∪ X.filter (G.Adj u) := by
      simp [X, G.notMem_neighborFinset_self a, S]
    rw [← G.card_neighborFinset_eq_degree u, hEq, card_insert_of_notMem haNot,
        card_union_of_disjoint hdisSX]
    omega
  -- Pointwise upper bound for every u ∈ S
  let term (u : Fin n) : ℕ :=
    (X.filter (G.Adj u)).card + (X.filter (lone u)).card + (S.filter (G.Adj u)).card +
      if u ∈ C.neighborFinset a then (7 + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8)) else 0
  have hpt : ∀ u ∈ S, term u ≤ 22 := by
    intro u hu
    have hG12 : G.degree u ≤ 12 := hdeg12 u
    have hGp := hpart_G u hu
    have hlone_le_ext : (X.filter (lone u)).card ≤ (X.filter (G.Adj u)).card :=
      card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
    by_cases huC : u ∈ C.neighborFinset a
    · simp only [term, huC, ↓reduceIte]
      have hCu8 : 8 ≤ C.degree u :=
        hdeg8 u ((C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp huC).symm⟩)
      -- Core neighbors of u in X are NOT lone!
      have hpart_C : 1 + ((C.neighborFinset u).filter (· ∈ S)).card +
          ((C.neighborFinset u).filter (· ∈ X)).card = C.degree u := by
        have huaC : C.Adj u a := ((C.mem_neighborFinset a u).mp huC).symm
        have hEq : C.neighborFinset u =
            insert a ((C.neighborFinset u).filter (· ∈ S) ∪ (C.neighborFinset u).filter (· ∈ X)) := by
          ext z
          simp only [mem_insert, mem_union, mem_filter, X]
          constructor
          · intro hz
            by_cases hza : z = a
            · exact Or.inl hza
            · by_cases hzS : z ∈ S
              · exact Or.inr (Or.inl ⟨hz, hzS⟩)
              · exact Or.inr (Or.inr ⟨hz, mem_erase.mpr ⟨hza, mem_sdiff.mpr ⟨mem_univ _, hzS⟩⟩⟩)
          · rintro (hza | ⟨hz, _⟩ | ⟨hz, _⟩)
            · rw [hza]; exact (C.mem_neighborFinset u a).mpr huaC
            · exact hz
            · exact hz
        have hdis : Disjoint ((C.neighborFinset u).filter (· ∈ S)) ((C.neighborFinset u).filter (· ∈ X)) :=
          disjoint_left.mpr fun z hz1 hz2 =>
            (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hz2).2)).2 (mem_filter.mp hz1).2
        have haNot : a ∉ (C.neighborFinset u).filter (· ∈ S) ∪ (C.neighborFinset u).filter (· ∈ X) := by
          simp [X, S]
        have hdeg_eq : C.degree u = (insert a ((C.neighborFinset u).filter (· ∈ S) ∪ (C.neighborFinset u).filter (· ∈ X))).card := by
          rw [← C.card_neighborFinset_eq_degree u]
          exact congrArg Finset.card hEq
        rw [card_insert_of_notMem haNot, card_union_of_disjoint hdis] at hdeg_eq
        omega
      have hCS_le : ((C.neighborFinset u).filter (· ∈ S)).card ≤ (S.filter (G.Adj u)).card := by
        apply card_le_card
        intro z hz
        obtain ⟨hzC, hzS⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hzS, hCG ((C.mem_neighborFinset u z).mp hzC)⟩
      have hCX_dis : Disjoint (X.filter (lone u)) ((C.neighborFinset u).filter (· ∈ X)) := by
        refine disjoint_left.mpr fun z hz1 hz2 => ?_
        have hlu := (mem_filter.mp hz1).2
        have huzC := (C.mem_neighborFinset u z).mp (mem_filter.mp hz2).1
        have hpos : 0 < (C.neighborFinset u ∩ C.neighborFinset z).card := by
          have := hcommon2 u z huzC; omega
        obtain ⟨w, hw⟩ := card_pos.mp hpos
        obtain ⟨hwu, hwz⟩ := mem_inter.mp hw
        exact hlu.2 ⟨w, hCG ((C.mem_neighborFinset u w).mp hwu), hCG ((C.mem_neighborFinset z w).mp hwz)⟩
      have hCX_sub : X.filter (lone u) ∪ (C.neighborFinset u).filter (· ∈ X) ⊆ X.filter (G.Adj u) := by
        intro z hz
        rcases mem_union.mp hz with h1 | h2
        · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2.1⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h2).2, hCG ((C.mem_neighborFinset u z).mp (mem_filter.mp h2).1)⟩
      have hlone_bound : (X.filter (lone u)).card + ((C.neighborFinset u).filter (· ∈ X)).card ≤
          (X.filter (G.Adj u)).card := by
        rw [← card_union_of_disjoint hCX_dis]
        exact card_le_card hCX_sub
      split_ifs <;> omega
    · simp only [term, huC, ↓reduceIte]
      omega
  -- Sum term(u) over S
  have hsum_le : ∑ u ∈ S, term u ≤ 264 := by
    calc (∑ u ∈ S, term u) ≤ ∑ _u ∈ S, 22 := sum_le_sum hpt
      _ = 264 := by simp [hScard]
  have hsum_eq : (∑ u ∈ S, term u) =
      (∑ x ∈ X, cost x) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) := by
    have hsplit : (∑ u ∈ S, term u) =
        (∑ u ∈ S, ((X.filter (G.Adj u)).card + (X.filter (lone u)).card)) +
        (∑ u ∈ S, (S.filter (G.Adj u)).card) +
        (∑ u ∈ S, if u ∈ C.neighborFinset a then
          (7 + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8)) else 0) := by
      simp only [term, sum_add_distrib]
    rw [hsplit, ← hswap]
    have hlast : (∑ u ∈ S, if u ∈ C.neighborFinset a then
          (7 + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8)) else 0) =
        7 * C.degree a +
        2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
        (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hNCsub]
      rw [sum_add_distrib, sum_add_distrib]
      have h1 : (∑ _u ∈ C.neighborFinset a, 7) = 7 * C.degree a := by
        simp [C.card_neighborFinset_eq_degree, mul_comm]
      have h2 : (∑ u ∈ C.neighborFinset a, if G.degree u < 12 then 2 else 0) =
          2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card := by
        rw [← sum_filter]; simp [mul_comm]
      rw [h1, h2]
    rw [hlast]
    omega
  omega


private lemma full_vertex_profile_61 (G C : SimpleGraph (Fin 61)) (hG4 : G.CliqueFree 4)
    (hCG : C ≤ G) (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hbad : ¬ TriCol C) (hmin : ∀ D : SimpleGraph (Fin 61), D < C → TriCol D)
    (hnofree13 : ¬ ∃ B : Finset (Fin 61), 13 ≤ B.card ∧
      ∀ K : Finset (Fin 61), G.IsBigMaximalClique K → ¬ (K ⊆ B))
    (a : Fin 61) (haC : 0 < C.degree a) (ha12 : G.degree a = 12) :
    (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) +
      7 * C.degree a +
      2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
      (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 96 ∧
    C.degree a ≤ 10 := by
  classical
  have hC4 : C.CliqueFree 4 := hG4.anti hCG
  have hdeg8 : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := fun v hv => core_deg_ge_eight hC4 hbad hmin v hv
  have hcommon2 : ∀ x y, C.Adj x y → 2 ≤ (C.neighborFinset x ∩ C.neighborFinset y).card := by
    intro x y hxy
    obtain ⟨w, z, hwz, hwx, hwy, hzx, hzy⟩ := core_two_common hbad hmin x y hxy
    have hsub : ({w, z} : Finset (Fin 61)) ⊆ C.neighborFinset x ∩ C.neighborFinset y := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with htw | htz
      · rw [htw]; exact mem_inter.mpr ⟨(C.mem_neighborFinset x w).mpr hwx.symm, (C.mem_neighborFinset y w).mpr hwy.symm⟩
      · rw [htz]; exact mem_inter.mpr ⟨(C.mem_neighborFinset x z).mpr hzx.symm, (C.mem_neighborFinset y z).mpr hzy.symm⟩
    simpa [card_pair hwz] using card_le_card hsub
  have hlow := pivot_cost_lower_12 G hG4 hnofree13 a ha12
  have hup := cost_upper_loss13_strong G C hCG hdeg12 hdeg8 hcommon2 a ha12
  dsimp only at hlow hup
  have hXcard : ((univ \ G.neighborFinset a).erase a).card = 48 := by
    have haU : a ∈ univ \ G.neighborFinset a := mem_sdiff.mpr ⟨mem_univ _, G.notMem_neighborFinset_self a⟩
    rw [card_erase_of_mem haU, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        G.card_neighborFinset_eq_degree, ha12]
  rw [hXcard] at hlow
  have htri20 : 20 ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card := by
    have hsub : C.neighborFinset a ⊆ G.neighborFinset a := fun u hu =>
      (G.mem_neighborFinset a u).mpr (hCG ((C.mem_neighborFinset a u).mp hu))
    calc 20 ≤ ∑ u ∈ C.neighborFinset a, ((C.neighborFinset a).filter (C.Adj u)).card :=
            core_tri_ge_ten hC4 hbad hmin a haC
      _ ≤ ∑ u ∈ C.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
            sum_le_sum fun u _ => card_le_card (fun z hz =>
              mem_filter.mpr ⟨hsub (mem_filter.mp hz).1, hCG (mem_filter.mp hz).2⟩)
      _ ≤ ∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

end Helpers

/-- Non-full critical core at `n = 61`: every active vertex of the critical core `C ≤ G`
has ambient degree at most 11 in `G`. -/
def H1 : Prop :=
  Erdos151.H 61 = 13 →
    ∀ G : SimpleGraph (Fin 61), G.CliqueFree 4 →
    (∀ v, G.degree v ≤ 12) →
    (∃ C : SimpleGraph (Fin 61), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (∀ v, 0 < C.degree v →
        20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      3 * (∑ v : Fin 61, C.degree v) ≤
        ∑ v : Fin 61, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card ∧
      (∀ v, 0 < C.degree v → G.degree v ≤ 11)) →
    G.cliqueTransversalNumber ≤ 48

/-- Critical core at `n = 61` containing at least one degree-12 active vertex, equipped with
minimum core degree `≥ 8`, `≥ 10` core triangles per vertex, `≥ 2` common core neighbors per
edge, Seymour's global incidence rank bound, and the strengthened degree-12 pivot-cost bound
(`≤ 96`, forcing `C.degree a ≤ 10`). -/
def H2 : Prop :=
  Erdos151.H 61 = 13 →
    ∀ G : SimpleGraph (Fin 61), G.CliqueFree 4 →
    (∀ v, G.degree v ≤ 12) →
    (∃ C : SimpleGraph (Fin 61), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (∀ v, 0 < C.degree v →
        20 ≤ ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      3 * (∑ v : Fin 61, C.degree v) ≤
        ∑ v : Fin 61, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card ∧
      (∃ v, 0 < C.degree v ∧ G.degree v = 12) ∧
      (∀ a, 0 < C.degree a → G.degree a = 12 →
        (∑ u ∈ G.neighborFinset a, ((G.neighborFinset a).filter (G.Adj u)).card) +
          7 * C.degree a +
          2 * ((C.neighborFinset a).filter (fun u => G.degree u < 12)).card +
          (∑ u ∈ C.neighborFinset a, (C.degree u - 8)) ≤ 96 ∧
        C.degree a ≤ 10)) →
    G.cliqueTransversalNumber ≤ 48

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro hH1 hH2 n hn61 hH13 _hjump G hG4 hdeg _hedge
  by_cases hle60 : n ≤ 60
  · exfalso
    have := R313.H_le_of_le_60 hle60
    omega
  have hn : n = 61 := by omega
  subst hn
  have hdeg12 : ∀ v : Fin 61, G.degree v ≤ 12 := by
    intro v
    have heq : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
    have h := hdeg v
    rw [heq, G.card_neighborFinset_eq_degree, hH13] at h
    omega
  by_cases hcol : TriCol G
  · exact bound_of_triCol G hcol
  obtain ⟨C, hCG, hbad, hmin⟩ := exists_minimal_uncol G hcol
  by_cases hfree13 : ∃ B : Finset (Fin 61), 13 ≤ B.card ∧
      ∀ K : Finset (Fin 61), G.IsBigMaximalClique K → ¬ (K ⊆ B)
  · obtain ⟨B, hBc, hBf⟩ := hfree13
    exact transversal_le_of_free G B (by omega) hBf
  have hC4 : C.CliqueFree 4 := hG4.anti hCG
  rw [hH13]
  show G.cliqueTransversalNumber ≤ 48
  by_cases hex12 : ∃ v, 0 < C.degree v ∧ G.degree v = 12
  · exact hH2 hH13 G hG4 hdeg12 ⟨C, hCG, core_nonempty hbad,
      fun v hv => core_deg_ge_eight hC4 hbad hmin v hv,
      fun v hv => core_tri_ge_ten hC4 hbad hmin v hv,
      fun a b hab => core_two_common hbad hmin a b hab,
      seymour_global_sum C hbad hmin,
      hex12,
      fun a haC ha12 => full_vertex_profile_61 G C hG4 hCG hdeg12 hbad hmin hfree13 a haC ha12⟩
  · push_neg at hex12
    exact hH1 hH13 G hG4 hdeg12 ⟨C, hCG, core_nonempty hbad,
      fun v hv => core_deg_ge_eight hC4 hbad hmin v hv,
      fun v hv => core_tri_ge_ten hC4 hbad hmin v hv,
      fun a b hab => core_two_common hbad hmin a b hab,
      seymour_global_sum C hbad hmin,
      fun v hv => by have := hex12 v hv; have := hdeg12 v; omega⟩

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1_H2_R1
