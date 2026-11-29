import OMAStatements.S_oeis_a221589
import Mathlib

namespace A221589Proof

open OMA.S_oeis_a221589
open PowerSeries

/-! ### Part 0: Compact Binary Tree Lookup and Fast Nat/Bool Helpers -/

inductive T : Type
  | L : Nat → T
  | N : T → T → T

def T.g : T → Nat → Nat → Nat
  | T.L v, _, _ => v
  | T.N l r, b, k => if (k &&& b) == 0 then l.g (b >>> 1) k else r.g (b >>> 1) k

def natAll (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && natAll P n

lemma natAll_spec (P : Nat → Bool) (n : Nat) (h : natAll P n = true) :
    ∀ k < n, P k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [natAll, Bool.and_eq_true] at h
    intro k hk
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact ih h.2 k (by omega)

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

lemma sum_fin_eq_natSum {N : Nat} (f : Fin N → Nat) :
    (∑ i : Fin N, f i) = natSum (fun k => if h : k < N then f ⟨k, h⟩ else 0) N := by
  have h : ∀ m (hm : m ≤ N),
      (∑ i : Fin m, f ⟨i.val, by omega⟩) =
      natSum (fun k => if h : k < N then f ⟨k, h⟩ else 0) m := by
    intro m hm
    induction m with
    | zero => simp [natSum]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), natSum]
      have hlt : m < N := by omega
      simp [hlt]
  simpa using h N (le_refl N)

lemma natSum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k = g k) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

def canonRowsT : T := T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x40)) (T.N (T.L 0x10) (T.L 0x50))) (T.N (T.N (T.L 0x90) (T.L 0x4)) (T.N (T.L 0x44) (T.L 0x84)))) (T.N (T.N (T.N (T.L 0x14) (T.L 0x54)) (T.N (T.L 0x94) (T.L 0x24))) (T.N (T.N (T.L 0x64) (T.L 0xa4)) (T.N (T.L 0xe4) (T.L 0x0))))
def nfaStateT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x690) (T.L 0xa90)) (T.N (T.L 0x6a0) (T.L 0xaa0))) (T.N (T.N (T.L 0x191) (T.L 0x591)) (T.N (T.L 0x991) (T.L 0x291)))) (T.N (T.N (T.N (T.L 0x691) (T.L 0x1a1)) (T.N (T.L 0x5a1) (T.L 0x9a1))) (T.N (T.N (T.L 0x2a1) (T.L 0x6a1)) (T.N (T.L 0xaa1) (T.L 0x52))))) (T.N (T.N (T.N (T.N (T.L 0x452) (T.L 0x152)) (T.N (T.L 0x552) (T.L 0x252))) (T.N (T.N (T.L 0x652) (T.L 0x492)) (T.N (T.L 0x892) (T.L 0x592)))) (T.N (T.N (T.N (T.L 0x992) (T.L 0x692)) (T.N (T.L 0xa2) (T.L 0x4a2))) (T.N (T.N (T.L 0x8a2) (T.L 0x1a2)) (T.N (T.L 0x5a2) (T.L 0x9a2)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x2a2) (T.L 0x6a2)) (T.N (T.L 0x553) (T.L 0x653))) (T.N (T.N (T.L 0xa53) (T.L 0x593)) (T.N (T.L 0x693) (T.L 0xa93)))) (T.N (T.N (T.N (T.L 0x5a3) (T.L 0x6a3)) (T.N (T.L 0xaa3) (T.L 0x54))) (T.N (T.N (T.L 0x454) (T.L 0x854)) (T.N (T.L 0x154) (T.L 0x554))))) (T.N (T.N (T.N (T.N (T.L 0x954) (T.L 0x254)) (T.N (T.L 0x654) (T.L 0x94))) (T.N (T.N (T.L 0x494) (T.L 0x194)) (T.N (T.L 0x594) (T.L 0x294)))) (T.N (T.N (T.N (T.L 0xa4) (T.L 0x4a4)) (T.N (T.L 0x8a4) (T.L 0x1a4))) (T.N (T.N (T.L 0x5a4) (T.L 0x9a4)) (T.N (T.L 0x2a4) (T.L 0x6a4))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x505) (T.L 0xa05)) (T.N (T.L 0x545) (T.L 0xa45))) (T.N (T.N (T.L 0x585) (T.L 0xa85)) (T.N (T.L 0x515) (T.L 0x615)))) (T.N (T.N (T.N (T.L 0xa15) (T.L 0x555)) (T.N (T.L 0x655) (T.L 0xa55))) (T.N (T.N (T.L 0x595) (T.L 0x695)) (T.N (T.L 0xa95) (T.L 0x625))))) (T.N (T.N (T.N (T.N (T.L 0xa25) (T.L 0x665)) (T.N (T.L 0xa65) (T.L 0x6))) (T.N (T.N (T.L 0x406) (T.L 0x106)) (T.N (T.L 0x506) (T.L 0x206)))) (T.N (T.N (T.N (T.L 0x46) (T.L 0x446)) (T.N (T.L 0x846) (T.L 0x146))) (T.N (T.N (T.L 0x546) (T.L 0x246)) (T.N (T.L 0x86) (T.L 0x486)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x886) (T.L 0x186)) (T.N (T.L 0x586) (T.L 0x286))) (T.N (T.N (T.L 0x16) (T.L 0x416)) (T.N (T.L 0x116) (T.L 0x516)))) (T.N (T.N (T.N (T.L 0x216) (T.L 0x616)) (T.N (T.L 0x56) (T.L 0x456))) (T.N (T.N (T.L 0x856) (T.L 0x156)) (T.N (T.L 0x556) (T.L 0x956))))) (T.N (T.N (T.N (T.N (T.L 0x256) (T.L 0x656)) (T.N (T.L 0x496) (T.L 0x896))) (T.N (T.N (T.L 0x596) (T.L 0x996)) (T.N (T.L 0x696) (T.L 0x126)))) (T.N (T.N (T.N (T.L 0x526) (T.L 0x226)) (T.N (T.L 0x626) (T.L 0x566))) (T.N (T.N (T.L 0x966) (T.L 0x666)) (T.N (T.L 0x7) (T.L 0x407)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x807) (T.L 0x107)) (T.N (T.L 0x507) (T.L 0x207))) (T.N (T.N (T.L 0x47) (T.L 0x447)) (T.N (T.L 0x847) (T.L 0x147)))) (T.N (T.N (T.N (T.L 0x547) (T.L 0x247)) (T.N (T.L 0x87) (T.L 0x487))) (T.N (T.N (T.L 0x887) (T.L 0x187)) (T.N (T.L 0x587) (T.L 0x287))))) (T.N (T.N (T.N (T.N (T.L 0x17) (T.L 0x417)) (T.N (T.L 0x817) (T.L 0x117))) (T.N (T.N (T.L 0x517) (T.L 0x917)) (T.N (T.L 0x217) (T.L 0x617)))) (T.N (T.N (T.N (T.L 0x57) (T.L 0x457)) (T.N (T.L 0x857) (T.L 0x157))) (T.N (T.N (T.L 0x557) (T.L 0x957)) (T.N (T.L 0x257) (T.L 0x657)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x97) (T.L 0x497)) (T.N (T.L 0x197) (T.L 0x597))) (T.N (T.N (T.L 0x297) (T.L 0x127)) (T.N (T.L 0x527) (T.L 0x927)))) (T.N (T.N (T.N (T.L 0x227) (T.L 0x627)) (T.N (T.L 0x167) (T.L 0x567))) (T.N (T.N (T.L 0x267) (T.L 0x148)) (T.N (T.L 0x548) (T.L 0x948))))) (T.N (T.N (T.N (T.N (T.L 0x248) (T.L 0x648)) (T.N (T.L 0x188) (T.L 0x588))) (T.N (T.N (T.L 0x988) (T.L 0x288)) (T.N (T.L 0x688) (T.L 0xa88)))) (T.N (T.N (T.N (T.L 0x158) (T.L 0x558)) (T.N (T.L 0x958) (T.L 0x258))) (T.N (T.N (T.L 0x658) (T.L 0x198)) (T.N (T.L 0x598) (T.L 0x998))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x298) (T.L 0x698)) (T.N (T.L 0xa98) (T.L 0x168))) (T.N (T.N (T.L 0x568) (T.L 0x968)) (T.N (T.L 0x268) (T.L 0x668)))) (T.N (T.N (T.N (T.L 0x2a8) (T.L 0x6a8)) (T.N (T.L 0x649) (T.L 0xa49))) (T.N (T.N (T.L 0x689) (T.L 0xa89)) (T.N (T.L 0x659) (T.L 0xa59))))) (T.N (T.N (T.N (T.N (T.L 0x699) (T.L 0xa99)) (T.N (T.L 0x669) (T.L 0xa69))) (T.N (T.N (T.L 0xaa9) (T.L 0x14a)) (T.N (T.L 0x54a) (T.L 0x94a)))) (T.N (T.N (T.N (T.L 0x24a) (T.L 0x64a)) (T.N (T.L 0x18a) (T.L 0x58a))) (T.N (T.N (T.L 0x98a) (T.L 0x28a)) (T.N (T.L 0x68a) (T.L 0xa8a)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x15a) (T.L 0x55a)) (T.N (T.L 0x95a) (T.L 0x25a))) (T.N (T.N (T.L 0x65a) (T.L 0x19a)) (T.N (T.L 0x59a) (T.L 0x99a)))) (T.N (T.N (T.N (T.L 0x29a) (T.L 0x69a)) (T.N (T.L 0xa9a) (T.L 0x16a))) (T.N (T.N (T.L 0x56a) (T.L 0x96a)) (T.N (T.L 0x26a) (T.L 0x66a))))) (T.N (T.N (T.N (T.N (T.L 0x2aa) (T.L 0x6aa)) (T.N (T.L 0xb) (T.L 0x40b))) (T.N (T.N (T.L 0x80b) (T.L 0x10b)) (T.N (T.L 0x50b) (T.L 0x90b)))) (T.N (T.N (T.N (T.L 0x20b) (T.L 0x60b)) (T.N (T.L 0x4b) (T.L 0x44b))) (T.N (T.N (T.L 0x84b) (T.L 0x14b)) (T.N (T.L 0x54b) (T.L 0x94b))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x24b) (T.L 0x64b)) (T.N (T.L 0x8b) (T.L 0x48b))) (T.N (T.N (T.L 0x88b) (T.L 0x18b)) (T.N (T.L 0x58b) (T.L 0x28b)))) (T.N (T.N (T.N (T.L 0x1b) (T.L 0x41b)) (T.N (T.L 0x81b) (T.L 0x11b))) (T.N (T.N (T.L 0x51b) (T.L 0x91b)) (T.N (T.L 0x21b) (T.L 0x61b))))) (T.N (T.N (T.N (T.N (T.L 0x5b) (T.L 0x45b)) (T.N (T.L 0x85b) (T.L 0x15b))) (T.N (T.N (T.L 0x55b) (T.L 0x25b)) (T.N (T.L 0x9b) (T.L 0x49b)))) (T.N (T.N (T.N (T.L 0x19b) (T.L 0x2b)) (T.N (T.L 0x42b) (T.L 0x82b))) (T.N (T.N (T.L 0x12b) (T.L 0x52b)) (T.N (T.L 0x22b) (T.L 0x6b)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x46b) (T.L 0x16b)) (T.N (T.L 0xc) (T.L 0x40c))) (T.N (T.N (T.L 0x10c) (T.L 0x50c)) (T.N (T.L 0x20c) (T.L 0x60c)))) (T.N (T.N (T.N (T.L 0x4c) (T.L 0x44c)) (T.N (T.L 0x84c) (T.L 0x14c))) (T.N (T.N (T.L 0x54c) (T.L 0x94c)) (T.N (T.L 0x24c) (T.L 0x64c))))) (T.N (T.N (T.N (T.N (T.L 0x8c) (T.L 0x48c)) (T.N (T.L 0x88c) (T.L 0x18c))) (T.N (T.N (T.L 0x58c) (T.L 0x98c)) (T.N (T.L 0x28c) (T.L 0x68c)))) (T.N (T.N (T.N (T.L 0x1c) (T.L 0x41c)) (T.N (T.L 0x11c) (T.L 0x51c))) (T.N (T.N (T.L 0x21c) (T.L 0x61c)) (T.N (T.L 0x5c) (T.L 0x45c))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x85c) (T.L 0x15c)) (T.N (T.L 0x55c) (T.L 0x95c))) (T.N (T.N (T.L 0x25c) (T.L 0x65c)) (T.N (T.L 0x49c) (T.L 0x89c)))) (T.N (T.N (T.N (T.L 0x59c) (T.L 0x2c)) (T.N (T.L 0x42c) (T.L 0x12c))) (T.N (T.N (T.L 0x52c) (T.L 0x22c)) (T.N (T.L 0x46c) (T.L 0x86c))))) (T.N (T.N (T.N (T.N (T.L 0x56c) (T.L 0x50d)) (T.N (T.L 0x60d) (T.L 0xa0d))) (T.N (T.N (T.L 0x54d) (T.L 0x64d)) (T.N (T.L 0xa4d) (T.L 0x58d)))) (T.N (T.N (T.N (T.L 0x68d) (T.L 0xa8d)) (T.N (T.L 0x51d) (T.L 0x61d))) (T.N (T.N (T.L 0xa1d) (T.L 0x55d)) (T.N (T.L 0x65d) (T.L 0xa5d)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x59d) (T.L 0xa9d)) (T.N (T.L 0x52d) (T.L 0xa2d))) (T.N (T.N (T.L 0x56d) (T.L 0xa6d)) (T.N (T.L 0xe) (T.L 0x40e)))) (T.N (T.N (T.N (T.L 0x80e) (T.L 0x10e)) (T.N (T.L 0x50e) (T.L 0x90e))) (T.N (T.N (T.L 0x20e) (T.L 0x60e)) (T.N (T.L 0x4e) (T.L 0x44e))))) (T.N (T.N (T.N (T.N (T.L 0x84e) (T.L 0x14e)) (T.N (T.L 0x54e) (T.L 0x94e))) (T.N (T.N (T.L 0x24e) (T.L 0x64e)) (T.N (T.L 0x8e) (T.L 0x48e)))) (T.N (T.N (T.N (T.L 0x88e) (T.L 0x18e)) (T.N (T.L 0x58e) (T.L 0x28e))) (T.N (T.N (T.L 0x1e) (T.L 0x41e)) (T.N (T.L 0x81e) (T.L 0x11e)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x51e) (T.L 0x91e)) (T.N (T.L 0x21e) (T.L 0x61e))) (T.N (T.N (T.L 0x5e) (T.L 0x45e)) (T.N (T.L 0x85e) (T.L 0x15e)))) (T.N (T.N (T.N (T.L 0x55e) (T.L 0x25e)) (T.N (T.L 0x9e) (T.L 0x49e))) (T.N (T.N (T.L 0x19e) (T.L 0x2e)) (T.N (T.L 0x42e) (T.L 0x82e))))) (T.N (T.N (T.N (T.N (T.L 0x12e) (T.L 0x52e)) (T.N (T.L 0x22e) (T.L 0x6e))) (T.N (T.N (T.L 0x46e) (T.L 0x16e)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))))
def r2InfoT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x690) (T.L 0x649)) (T.N (T.L 0x649) (T.L 0x649))) (T.N (T.N (T.L 0x505) (T.L 0x553)) (T.N (T.L 0x50d) (T.L 0x50d)))) (T.N (T.N (T.N (T.L 0x505) (T.L 0x50d)) (T.N (T.L 0x553) (T.L 0x50d))) (T.N (T.N (T.L 0x505) (T.L 0x50d)) (T.N (T.L 0x50d) (T.L 0x553))))) (T.N (T.N (T.N (T.N (T.L 0x52) (T.L 0x6)) (T.N (T.L 0xc) (T.L 0xc))) (T.N (T.N (T.L 0x148) (T.L 0x191)) (T.N (T.L 0x14a) (T.L 0x14a)))) (T.N (T.N (T.N (T.L 0xb) (T.L 0x7)) (T.N (T.L 0x54) (T.L 0xe))) (T.N (T.N (T.L 0xb) (T.L 0x7)) (T.N (T.L 0xe) (T.L 0x54)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x52) (T.L 0xc)) (T.N (T.L 0x6) (T.L 0xc))) (T.N (T.N (T.L 0xb) (T.L 0x54)) (T.N (T.L 0x7) (T.L 0xe)))) (T.N (T.N (T.N (T.L 0x148) (T.L 0x14a)) (T.N (T.L 0x191) (T.L 0x14a))) (T.N (T.N (T.L 0xb) (T.L 0xe)) (T.N (T.L 0x7) (T.L 0x54))))) (T.N (T.N (T.N (T.N (T.L 0x52) (T.L 0xc)) (T.N (T.L 0xc) (T.L 0x6))) (T.N (T.N (T.L 0xb) (T.L 0x54)) (T.N (T.L 0xe) (T.L 0x7)))) (T.N (T.N (T.N (T.L 0xb) (T.L 0xe)) (T.N (T.L 0x54) (T.L 0x7))) (T.N (T.N (T.L 0x148) (T.L 0x14a)) (T.N (T.L 0x14a) (T.L 0x191))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x191) (T.L 0x148)) (T.N (T.L 0x14a) (T.L 0x14a))) (T.N (T.N (T.L 0x6) (T.L 0x52)) (T.N (T.L 0xc) (T.L 0xc)))) (T.N (T.N (T.N (T.L 0x7) (T.L 0xb)) (T.N (T.L 0x54) (T.L 0xe))) (T.N (T.N (T.L 0x7) (T.L 0xb)) (T.N (T.L 0xe) (T.L 0x54))))) (T.N (T.N (T.N (T.N (T.L 0x553) (T.L 0x505)) (T.N (T.L 0x50d) (T.L 0x50d))) (T.N (T.N (T.L 0x649) (T.L 0x690)) (T.N (T.L 0x649) (T.L 0x649)))) (T.N (T.N (T.N (T.L 0x50d) (T.L 0x505)) (T.N (T.L 0x553) (T.L 0x50d))) (T.N (T.N (T.L 0x50d) (T.L 0x505)) (T.N (T.L 0x50d) (T.L 0x553)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x54) (T.L 0xb)) (T.N (T.L 0x7) (T.L 0xe))) (T.N (T.N (T.L 0xc) (T.L 0x52)) (T.N (T.L 0x6) (T.L 0xc)))) (T.N (T.N (T.N (T.L 0x14a) (T.L 0x148)) (T.N (T.L 0x191) (T.L 0x14a))) (T.N (T.N (T.L 0xe) (T.L 0xb)) (T.N (T.L 0x7) (T.L 0x54))))) (T.N (T.N (T.N (T.N (T.L 0x54) (T.L 0xb)) (T.N (T.L 0xe) (T.L 0x7))) (T.N (T.N (T.L 0xc) (T.L 0x52)) (T.N (T.L 0xc) (T.L 0x6)))) (T.N (T.N (T.N (T.L 0xe) (T.L 0xb)) (T.N (T.L 0x54) (T.L 0x7))) (T.N (T.N (T.L 0x14a) (T.L 0x148)) (T.N (T.L 0x14a) (T.L 0x191)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x191) (T.L 0x14a)) (T.N (T.L 0x148) (T.L 0x14a))) (T.N (T.N (T.L 0x7) (T.L 0x54)) (T.N (T.L 0xb) (T.L 0xe)))) (T.N (T.N (T.N (T.L 0x6) (T.L 0xc)) (T.N (T.L 0x52) (T.L 0xc))) (T.N (T.N (T.L 0x7) (T.L 0xe)) (T.N (T.L 0xb) (T.L 0x54))))) (T.N (T.N (T.N (T.N (T.L 0x54) (T.L 0x7)) (T.N (T.L 0xb) (T.L 0xe))) (T.N (T.N (T.L 0x14a) (T.L 0x191)) (T.N (T.L 0x148) (T.L 0x14a)))) (T.N (T.N (T.N (T.L 0xc) (T.L 0x6)) (T.N (T.L 0x52) (T.L 0xc))) (T.N (T.N (T.L 0xe) (T.L 0x7)) (T.N (T.L 0xb) (T.L 0x54)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x553) (T.L 0x50d)) (T.N (T.L 0x505) (T.L 0x50d))) (T.N (T.N (T.L 0x50d) (T.L 0x553)) (T.N (T.L 0x505) (T.L 0x50d)))) (T.N (T.N (T.N (T.L 0x649) (T.L 0x649)) (T.N (T.L 0x690) (T.L 0x649))) (T.N (T.N (T.L 0x50d) (T.L 0x50d)) (T.N (T.L 0x505) (T.L 0x553))))) (T.N (T.N (T.N (T.N (T.L 0x54) (T.L 0xe)) (T.N (T.L 0xb) (T.L 0x7))) (T.N (T.N (T.L 0xe) (T.L 0x54)) (T.N (T.L 0xb) (T.L 0x7)))) (T.N (T.N (T.N (T.L 0xc) (T.L 0xc)) (T.N (T.L 0x52) (T.L 0x6))) (T.N (T.N (T.L 0x14a) (T.L 0x14a)) (T.N (T.L 0x148) (T.L 0x191))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x191) (T.L 0x14a)) (T.N (T.L 0x14a) (T.L 0x148))) (T.N (T.N (T.L 0x7) (T.L 0x54)) (T.N (T.L 0xe) (T.L 0xb)))) (T.N (T.N (T.N (T.L 0x7) (T.L 0xe)) (T.N (T.L 0x54) (T.L 0xb))) (T.N (T.N (T.L 0x6) (T.L 0xc)) (T.N (T.L 0xc) (T.L 0x52))))) (T.N (T.N (T.N (T.N (T.L 0x54) (T.L 0x7)) (T.N (T.L 0xe) (T.L 0xb))) (T.N (T.N (T.L 0x14a) (T.L 0x191)) (T.N (T.L 0x14a) (T.L 0x148)))) (T.N (T.N (T.N (T.L 0xe) (T.L 0x7)) (T.N (T.L 0x54) (T.L 0xb))) (T.N (T.N (T.L 0xc) (T.L 0x6)) (T.N (T.L 0xc) (T.L 0x52)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x54) (T.L 0xe)) (T.N (T.L 0x7) (T.L 0xb))) (T.N (T.N (T.L 0xe) (T.L 0x54)) (T.N (T.L 0x7) (T.L 0xb)))) (T.N (T.N (T.N (T.L 0x14a) (T.L 0x14a)) (T.N (T.L 0x191) (T.L 0x148))) (T.N (T.N (T.L 0xc) (T.L 0xc)) (T.N (T.L 0x6) (T.L 0x52))))) (T.N (T.N (T.N (T.N (T.L 0x553) (T.L 0x50d)) (T.N (T.L 0x50d) (T.L 0x505))) (T.N (T.N (T.L 0x50d) (T.L 0x553)) (T.N (T.L 0x50d) (T.L 0x505)))) (T.N (T.N (T.N (T.L 0x50d) (T.L 0x50d)) (T.N (T.L 0x553) (T.L 0x505))) (T.N (T.N (T.L 0x649) (T.L 0x649)) (T.N (T.L 0x649) (T.L 0x690))))))))
def canonPermT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x39))) (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc6) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc9) (T.L 0x1e))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4e) (T.L 0x39))))) (T.N (T.N (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x39))) (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc6) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x1b))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4b) (T.L 0x36)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xd8) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x2d))) (T.N (T.N (T.L 0xe4) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x27)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc9) (T.L 0x1e))) (T.N (T.N (T.L 0x6c) (T.L 0x63)) (T.N (T.L 0x4e) (T.L 0x1e))))) (T.N (T.N (T.N (T.N (T.L 0x78) (T.L 0xb1)) (T.N (T.L 0x8d) (T.L 0x39))) (T.N (T.N (T.L 0xb4) (T.L 0x72)) (T.N (T.L 0x87) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0x9c) (T.L 0x93)) (T.N (T.L 0x4e) (T.L 0x1e))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4e) (T.L 0x39))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x39))) (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc6) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc9) (T.L 0x1e))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4e) (T.L 0x39))))) (T.N (T.N (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x39))) (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc6) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x1b))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4b) (T.L 0x36)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xd8) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x2d))) (T.N (T.N (T.L 0xe4) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x27)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x1b))) (T.N (T.N (T.L 0x6c) (T.L 0x63)) (T.N (T.L 0x4b) (T.L 0x1b))))) (T.N (T.N (T.N (T.N (T.L 0x78) (T.L 0xb1)) (T.N (T.L 0x8d) (T.L 0x39))) (T.N (T.N (T.L 0xb4) (T.L 0x72)) (T.N (T.L 0x87) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0x9c) (T.L 0x93)) (T.N (T.L 0x4b) (T.L 0x1b))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4b) (T.L 0x36)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xd8) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x2d))) (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc6) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc9) (T.L 0x1e))) (T.N (T.N (T.L 0x6c) (T.L 0x72)) (T.N (T.L 0x4e) (T.L 0x2d))))) (T.N (T.N (T.N (T.N (T.L 0xe4) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x39))) (T.N (T.N (T.L 0xe4) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x27)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x1b))) (T.N (T.N (T.L 0x78) (T.L 0x63)) (T.N (T.L 0x4b) (T.L 0x27)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xd8) (T.L 0xe1)) (T.N (T.L 0xc9) (T.L 0x2d))) (T.N (T.N (T.L 0xe4) (T.L 0xd2)) (T.N (T.L 0xc6) (T.L 0x27)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0xd2)) (T.N (T.L 0xc9) (T.L 0x1e))) (T.N (T.N (T.L 0x6c) (T.L 0x63)) (T.N (T.L 0x4e) (T.L 0x1e))))) (T.N (T.N (T.N (T.N (T.L 0x6c) (T.L 0xb1)) (T.N (T.L 0x8d) (T.L 0x2d))) (T.N (T.N (T.L 0xb4) (T.L 0x63)) (T.N (T.L 0x87) (T.L 0x27)))) (T.N (T.N (T.N (T.L 0x9c) (T.L 0x93)) (T.N (T.L 0x4e) (T.L 0x1e))) (T.N (T.N (T.L 0x6c) (T.L 0x63)) (T.N (T.L 0x4e) (T.L 0x1e))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x78) (T.L 0xb1)) (T.N (T.L 0x8d) (T.L 0x39))) (T.N (T.N (T.L 0xb4) (T.L 0xb1)) (T.N (T.L 0xc6) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0x9c) (T.L 0xd2)) (T.N (T.L 0x8d) (T.L 0x1e))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4e) (T.L 0x39))))) (T.N (T.N (T.N (T.N (T.L 0xb4) (T.L 0xb1)) (T.N (T.L 0xc9) (T.L 0x39))) (T.N (T.N (T.L 0xb4) (T.L 0x72)) (T.N (T.L 0x87) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0xd8) (T.L 0x93)) (T.N (T.L 0x87) (T.L 0x1b))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4b) (T.L 0x36)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x9c) (T.L 0xe1)) (T.N (T.L 0x8d) (T.L 0x2d))) (T.N (T.N (T.L 0xe4) (T.L 0x93)) (T.N (T.L 0x87) (T.L 0x27)))) (T.N (T.N (T.N (T.L 0x9c) (T.L 0x93)) (T.N (T.L 0x4e) (T.L 0x1e))) (T.N (T.N (T.L 0x6c) (T.L 0x63)) (T.N (T.L 0x4e) (T.L 0x1e))))) (T.N (T.N (T.N (T.N (T.L 0x78) (T.L 0xb1)) (T.N (T.L 0x8d) (T.L 0x39))) (T.N (T.N (T.L 0xb4) (T.L 0x72)) (T.N (T.L 0x87) (T.L 0x36)))) (T.N (T.N (T.N (T.L 0x9c) (T.L 0x93)) (T.N (T.L 0x4e) (T.L 0x1e))) (T.N (T.N (T.L 0x78) (T.L 0x72)) (T.N (T.L 0x4e) (T.L 0x39))))))))
def minTransT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x1) (T.L 0x2)) (T.N (T.L 0x3) (T.L 0x4))) (T.N (T.N (T.L 0x5) (T.L 0x6)) (T.N (T.L 0x7) (T.L 0x8)))) (T.N (T.N (T.N (T.L 0x9) (T.L 0xa)) (T.N (T.L 0xb) (T.L 0xc))) (T.N (T.N (T.L 0xd) (T.L 0xc)) (T.N (T.L 0xe) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0xf)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x14)) (T.N (T.L 0x12) (T.L 0x13))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x15) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x17))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x13)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x18) (T.L 0x19)))) (T.N (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x1a) (T.L 0x1b))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x15) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x1c)) (T.N (T.L 0x18) (T.L 0x19)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x1a) (T.L 0x1b))) (T.N (T.N (T.L 0x10) (T.L 0x1d)) (T.N (T.L 0x1e) (T.L 0xf)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x1f) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x1b) (T.L 0x20))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x13)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x18) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x15) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x1c)) (T.N (T.L 0x18) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x1d)) (T.N (T.L 0x1e) (T.L 0xf))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0xf)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x1d)) (T.N (T.L 0x23) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x24)) (T.N (T.L 0x12) (T.L 0x13))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x18) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x15) (T.L 0xf))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x18) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x15) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x1c) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x1d) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x18) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x15) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x1a) (T.L 0x1b)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x18) (T.L 0x21)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x15) (T.L 0xf))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x25))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x26)) (T.N (T.L 0x12) (T.L 0x13))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x25))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13)))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x11)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x12) (T.L 0x13))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x22) (T.L 0x16)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x26)) (T.N (T.L 0x12) (T.L 0x13))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x11) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))))))
def minAccBits : Nat := 0x7115d5acd2
def minParBits : Nat := 0xeea2a532c

/-! ### Part 1: Encodings, Symmetries, and Local Degree Decomposition -/

def maskBit (m : Fin 16) (c : Fin 4) : Bool :=
  ((m.val >>> c.val) &&& 1) == 1

def decodeMask {n : ℕ} (M : Fin n → Fin 16) : Fin n × Fin 4 → Prop :=
  fun p => maskBit (M p.1) p.2 = true

def encodeRowMask (f : Fin 4 → Bool) : Fin 16 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) + (if f 3 then 8 else 0),
    by split_ifs <;> omega⟩

lemma maskBit_encodeRowMask (f : Fin 4 → Bool) (c : Fin 4) :
    maskBit (encodeRowMask f) c = f c := by
  fin_cases c <;> cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    simp [maskBit, encodeRowMask, h0, h1, h2, h3]

lemma decodeMask_injective {n : ℕ} : Function.Injective (decodeMask (n := n)) := by
  intro M1 M2 h
  funext i
  have hb : ∀ c : Fin 4, maskBit (M1 i) c = maskBit (M2 i) c := by
    intro c
    have hc := congrFun h (i, c)
    simp only [decodeMask, eq_iff_iff] at hc
    cases h1 : maskBit (M1 i) c <;> cases h2 : maskBit (M2 i) c <;> simp_all
  have hcheck : ∀ x y : Fin 16, (∀ c : Fin 4, maskBit x c = maskBit y c) → x = y := by decide
  exact hcheck (M1 i) (M2 i) hb

open Classical in
noncomputable def encodeMask {n : ℕ} (P : Fin n × Fin 4 → Prop) : Fin n → Fin 16 :=
  fun i => encodeRowMask (fun c => decide (P (i, c)))

lemma decodeMask_encodeMask {n : ℕ} (P : Fin n × Fin 4 → Prop) :
    decodeMask (encodeMask P) = P := by
  funext ⟨i, c⟩
  simp only [decodeMask, encodeMask, maskBit_encodeRowMask, decide_eq_true_eq]

def Realizable {n : ℕ} (M : Fin n → Fin 16) : Prop :=
  ∃ f : Fin n × Fin 4 → Fin 4, eqOneMap f = decodeMask M

instance instDecidableIsNbr {n : ℕ} (p q : Fin n × Fin 4) : Decidable (IsNbr p q) := by
  unfold IsNbr; infer_instance

open Classical in
lemma a_eq_card_realizable (n : ℕ) :
    a n = (Finset.univ.filter (fun M : Fin n → Fin 16 => Realizable M)).card := by
  unfold a
  have hrange : Set.range (eqOneMap (n := n)) =
      decodeMask '' ({M : Fin n → Fin 16 | Realizable M}) := by
    ext P
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨encodeMask (eqOneMap f), ⟨f, (decodeMask_encodeMask _).symm⟩, decodeMask_encodeMask _⟩
    · rintro ⟨M, ⟨f, hf⟩, rfl⟩
      exact ⟨f, hf⟩
  rw [hrange, Set.ncard_image_of_injective _ decodeMask_injective]
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext M
  simp

lemma eqOneMap_iff_filter_card {n : ℕ} (f : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) :
    eqOneMap f p ↔ (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1 := by
  unfold eqOneMap
  rw [Set.ncard_eq_toFinset_card']
  have hset : ({q | IsNbr p q ∧ f q = f p} : Set (Fin n × Fin 4)).toFinset =
      Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p) := by
    ext q; simp
  rw [hset]

lemma isNbr_symm {n : ℕ} {p q : Fin n × Fin 4} (h : IsNbr p q) : IsNbr q p := by
  unfold IsNbr at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
  · left; exact ⟨h1.symm, Or.inr h2⟩
  · left; exact ⟨h1.symm, Or.inl h2⟩
  · right; left; exact ⟨h1.symm, Or.inr h2⟩
  · right; left; exact ⟨h1.symm, Or.inl h2⟩
  · right; right; exact ⟨Or.inr h1, Or.inr h2⟩
  · right; right; exact ⟨Or.inr h1, Or.inl h2⟩
  · right; right; exact ⟨Or.inl h1, Or.inr h2⟩
  · right; right; exact ⟨Or.inl h1, Or.inl h2⟩

lemma isNbr_irrefl {n : ℕ} (p : Fin n × Fin 4) : ¬ IsNbr p p := by
  unfold IsNbr
  omega

lemma eqOneMap_comp_perm {n : ℕ} (π : Equiv.Perm (Fin 4)) (f : Fin n × Fin 4 → Fin 4) :
    eqOneMap (fun p => π (f p)) = eqOneMap f := by
  funext p
  unfold eqOneMap
  simp only [π.injective.eq_iff]

def revMask (m : Fin 16) : Fin 16 :=
  encodeRowMask (fun c => maskBit m ⟨3 - c.val, by omega⟩)

lemma maskBit_revMask (m : Fin 16) (c : Fin 4) :
    maskBit (revMask m) c = maskBit m ⟨3 - c.val, by omega⟩ :=
  maskBit_encodeRowMask _ c

def hflipCoord {n : ℕ} (p : Fin n × Fin 4) : Fin n × Fin 4 :=
  (p.1, ⟨3 - p.2.val, by omega⟩)

lemma hflipCoord_invol {n : ℕ} (p : Fin n × Fin 4) : hflipCoord (hflipCoord p) = p := by
  rcases p with ⟨i, ⟨c, hc⟩⟩
  refine Prod.ext rfl (Fin.ext ?_)
  simp only [hflipCoord]
  omega

lemma isNbr_hflip {n : ℕ} {p q : Fin n × Fin 4} :
    IsNbr (hflipCoord p) (hflipCoord q) ↔ IsNbr p q := by
  rcases p with ⟨⟨i, hi⟩, ⟨c, hc⟩⟩
  rcases q with ⟨⟨j, hj⟩, ⟨d, hd⟩⟩
  simp only [IsNbr, hflipCoord, Fin.mk.injEq]
  omega

lemma eqOneMap_hflip {n : ℕ} (f : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) :
    eqOneMap (fun q => f (hflipCoord q)) p ↔ eqOneMap f (hflipCoord p) := by
  rw [eqOneMap_iff_filter_card, eqOneMap_iff_filter_card]
  have hcard :
      (Finset.univ.filter (fun q => IsNbr p q ∧ f (hflipCoord q) = f (hflipCoord p))).card =
      (Finset.univ.filter (fun q => IsNbr (hflipCoord p) q ∧ f q = f (hflipCoord p))).card := by
    apply Finset.card_bij (fun q _ => hflipCoord q)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨isNbr_hflip.mpr hq.1, hq.2⟩
    · intro q1 _ q2 _ h
      have h' := congrArg hflipCoord h
      simpa [hflipCoord_invol] using h'
    · intro q hq
      refine ⟨hflipCoord q, ?_, hflipCoord_invol q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [hflipCoord_invol]
      exact ⟨by simpa [hflipCoord_invol] using (isNbr_hflip (p := hflipCoord p) (q := q)).mpr hq.1, hq.2⟩
  rw [hcard]

lemma Realizable.hflip {n : ℕ} {M : Fin n → Fin 16} (h : Realizable M) :
    Realizable (fun i => revMask (M i)) := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun p => f (hflipCoord p), ?_⟩
  funext p
  rw [eq_iff_iff, eqOneMap_hflip, hf]
  simp only [decodeMask, hflipCoord, maskBit_revMask]

def vflipCoord {n : ℕ} (p : Fin n × Fin 4) : Fin n × Fin 4 :=
  (⟨n - 1 - p.1.val, by omega⟩, p.2)

lemma vflipCoord_invol {n : ℕ} (p : Fin n × Fin 4) : vflipCoord (vflipCoord p) = p := by
  rcases p with ⟨⟨i, hi⟩, c⟩
  refine Prod.ext (Fin.ext ?_) rfl
  simp only [vflipCoord]
  omega

lemma isNbr_vflip {n : ℕ} {p q : Fin n × Fin 4} :
    IsNbr (vflipCoord p) (vflipCoord q) ↔ IsNbr p q := by
  rcases p with ⟨⟨i, hi⟩, ⟨c, hc⟩⟩
  rcases q with ⟨⟨j, hj⟩, ⟨d, hd⟩⟩
  simp only [IsNbr, vflipCoord, Fin.mk.injEq]
  omega

lemma eqOneMap_vflip {n : ℕ} (f : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) :
    eqOneMap (fun q => f (vflipCoord q)) p ↔ eqOneMap f (vflipCoord p) := by
  rw [eqOneMap_iff_filter_card, eqOneMap_iff_filter_card]
  have hcard :
      (Finset.univ.filter (fun q => IsNbr p q ∧ f (vflipCoord q) = f (vflipCoord p))).card =
      (Finset.univ.filter (fun q => IsNbr (vflipCoord p) q ∧ f q = f (vflipCoord p))).card := by
    apply Finset.card_bij (fun q _ => vflipCoord q)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨isNbr_vflip.mpr hq.1, hq.2⟩
    · intro q1 _ q2 _ h
      have h' := congrArg vflipCoord h
      simpa [vflipCoord_invol] using h'
    · intro q hq
      refine ⟨vflipCoord q, ?_, vflipCoord_invol q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [vflipCoord_invol]
      exact ⟨by simpa [vflipCoord_invol] using (isNbr_vflip (p := vflipCoord p) (q := q)).mpr hq.1, hq.2⟩
  rw [hcard]

lemma Realizable.vflip {n : ℕ} {M : Fin n → Fin 16} (h : Realizable M) :
    Realizable (fun i : Fin n => M ⟨n - 1 - i.val, by omega⟩) := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun p => f (vflipCoord p), ?_⟩
  funext p
  rw [eq_iff_iff, eqOneMap_vflip, hf]
  rfl

/-! ### Row color encoding and local degree decomposition -/

def rowCol (r : Fin 256) (c : Fin 4) : Fin 4 :=
  ⟨(r.val >>> (2 * c.val)) &&& 3, by
    have : ((r.val >>> (2 * c.val)) &&& 3) < 4 := by
      rw [Nat.and_two_pow_sub_one_eq_mod _ 2]; exact Nat.mod_lt _ (by omega)
    exact this⟩

def encodeRowColors (g : Fin 4 → Fin 4) : Fin 256 :=
  ⟨(g 0).val + 4 * (g 1).val + 16 * (g 2).val + 64 * (g 3).val, by
    have h0 := (g 0).isLt; have h1 := (g 1).isLt; have h2 := (g 2).isLt; have h3 := (g 3).isLt
    omega⟩

lemma rowCol_encodeRowColors (g : Fin 4 → Fin 4) (c : Fin 4) :
    rowCol (encodeRowColors g) c = g c := by
  have h0 := (g 0).isLt; have h1 := (g 1).isLt; have h2 := (g 2).isLt; have h3 := (g 3).isLt
  fin_cases c
  · apply Fin.ext; simp only [rowCol, encodeRowColors, Fin.zero_eta,
      Nat.mul_zero, Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod _ 2]; omega
  · apply Fin.ext; simp only [rowCol, encodeRowColors, Fin.mk_one,
      Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 2]; omega
  · apply Fin.ext
    change (((g 0).val + 4 * (g 1).val + 16 * (g 2).val + 64 * (g 3).val) >>> 4) &&& 3 = (g 2).val
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 2]; omega
  · apply Fin.ext
    change (((g 0).val + 4 * (g 1).val + 16 * (g 2).val + 64 * (g 3).val) >>> 6) &&& 3 = (g 3).val
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 2]; omega

def degSameNat (r c : Nat) : Nat :=
  let c0 := r &&& 3
  let c1 := (r >>> 2) &&& 3
  let c2 := (r >>> 4) &&& 3
  let c3 := (r >>> 6) &&& 3
  match c with
  | 0 => if c0 == c1 then 1 else 0
  | 1 => (if c1 == c0 then 1 else 0) + (if c1 == c2 then 1 else 0)
  | 2 => (if c2 == c1 then 1 else 0) + (if c2 == c3 then 1 else 0)
  | _ => if c3 == c2 then 1 else 0

def degCrossNat (r1 r2 c : Nat) : Nat :=
  let a0 := r1 &&& 3; let a1 := (r1 >>> 2) &&& 3; let a2 := (r1 >>> 4) &&& 3; let a3 := (r1 >>> 6) &&& 3
  let b0 := r2 &&& 3; let b1 := (r2 >>> 2) &&& 3; let b2 := (r2 >>> 4) &&& 3; let b3 := (r2 >>> 6) &&& 3
  match c with
  | 0 => (if a0 == b0 then 1 else 0) + (if a0 == b1 then 1 else 0)
  | 1 => (if a1 == b0 then 1 else 0) + (if a1 == b1 then 1 else 0) + (if a1 == b2 then 1 else 0)
  | 2 => (if a2 == b1 then 1 else 0) + (if a2 == b2 then 1 else 0) + (if a2 == b3 then 1 else 0)
  | _ => (if a3 == b2 then 1 else 0) + (if a3 == b3 then 1 else 0)

def cap2 (x : Nat) : Nat := if x ≥ 2 then 2 else x

lemma cap2_add_eq_one (x y : Nat) : (cap2 x + y = 1) ↔ (x + y = 1) := by
  unfold cap2; split_ifs <;> omega

lemma degSameNat_eq_card (r : Fin 256) (c : Fin 4) :
    degSameNat r.val c.val =
      (Finset.univ.filter (fun c' : Fin 4 =>
        (c.val + 1 = c'.val ∨ c'.val + 1 = c.val) ∧ rowCol r c' = rowCol r c)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  fin_cases c <;> simp [degSameNat, rowCol, Fin.ext_iff] <;> split_ifs <;> omega

lemma degCrossNat_eq_card (r1 r2 : Fin 256) (c : Fin 4) :
    degCrossNat r1.val r2.val c.val =
      (Finset.univ.filter (fun c' : Fin 4 =>
        (c' = c ∨ c.val + 1 = c'.val ∨ c'.val + 1 = c.val) ∧ rowCol r2 c' = rowCol r1 c)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  fin_cases c <;> simp [degCrossNat, rowCol, Fin.ext_iff] <;> split_ifs <;> omega

lemma nbr_card_decomp {n : ℕ} (rows : Fin n → Fin 256) (i : Fin n) (c : Fin 4) :
    let f : Fin n × Fin 4 → Fin 4 := fun p => rowCol (rows p.1) p.2
    (Finset.univ.filter (fun q : Fin n × Fin 4 => IsNbr (i, c) q ∧ f q = f (i, c))).card =
      (if h : 0 < i.val then degCrossNat (rows i).val (rows ⟨i.val - 1, by omega⟩).val c.val else 0) +
      degSameNat (rows i).val c.val +
      (if h : i.val + 1 < n then degCrossNat (rows i).val (rows ⟨i.val + 1, by omega⟩).val c.val else 0) := by
  intro f
  set S := Finset.univ.filter (fun q : Fin n × Fin 4 => IsNbr (i, c) q ∧ f q = f (i, c))
  set Sprev := S.filter (fun q => q.1.val + 1 = i.val)
  set Ssame := S.filter (fun q => q.1.val = i.val)
  set Snext := S.filter (fun q => i.val + 1 = q.1.val)
  have hunion : S = Sprev ∪ Ssame ∪ Snext := by
    ext ⟨qi, qc⟩
    simp only [Sprev, Ssame, Snext, Finset.mem_union, Finset.mem_filter, S, Finset.mem_univ, true_and]
    constructor
    · intro hq
      have hnb := hq.1
      unfold IsNbr at hnb
      simp only at hnb
      rcases hnb with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ | ⟨h1 | h1, _⟩
      · left; right; exact ⟨hq, by simpa using congrArg Fin.val h1.symm⟩
      · right; exact ⟨hq, h2⟩
      · left; left; exact ⟨hq, h2⟩
      · right; exact ⟨hq, h1⟩
      · left; left; exact ⟨hq, h1⟩
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hd1 : Disjoint Sprev Ssame := by
    rw [Finset.disjoint_left]; rintro ⟨qi, qc⟩ h1 h2
    simp only [Sprev, Ssame, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (Sprev ∪ Ssame) Snext := by
    rw [Finset.disjoint_left]; rintro ⟨qi, qc⟩ h1 h2
    simp only [Sprev, Ssame, Snext, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hsame : Ssame.card = degSameNat (rows i).val c.val := by
    rw [degSameNat_eq_card]
    apply Finset.card_bij (fun q _ => q.2)
    · rintro ⟨qi, qc⟩ hq
      simp only [Ssame, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hqi : qi = i := Fin.ext hq.2
      subst hqi
      refine ⟨?_, hq.1.2⟩
      have hnb := hq.1.1
      unfold IsNbr at hnb
      simp only at hnb
      rcases hnb with ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨h | h, _⟩
      · exact h
      · omega
      · omega
      · omega
      · omega
    · rintro ⟨q1, c1⟩ hq1 ⟨q2, c2⟩ hq2 heq
      simp only [Ssame, Finset.mem_filter] at hq1 hq2
      exact Prod.ext (Fin.ext (hq1.2.trans hq2.2.symm)) heq
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      refine ⟨(i, c'), ?_, rfl⟩
      simp only [Ssame, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨Or.inl ⟨rfl, hc'.1⟩, hc'.2⟩, trivial⟩
  have hprev : Sprev.card =
      if h : 0 < i.val then degCrossNat (rows i).val (rows ⟨i.val - 1, by omega⟩).val c.val else 0 := by
    split_ifs with hi
    · rw [degCrossNat_eq_card]
      apply Finset.card_bij (fun q _ => q.2)
      · rintro ⟨qi, qc⟩ hq
        simp only [Sprev, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hqi : qi = ⟨i.val - 1, by omega⟩ := Fin.ext (by
          change qi.val = i.val - 1
          have h2 : qi.val + 1 = i.val := hq.2
          omega)
        have hf := hq.1.2
        simp only [f, hqi] at hf
        refine ⟨?_, hf⟩
        have hnb := hq.1.1
        unfold IsNbr at hnb
        simp only at hnb
        rcases hnb with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
        · have h1v := congrArg Fin.val h1; omega
        · exact Or.inl h2.symm
        · exact Or.inr h2
      · rintro ⟨q1, c1⟩ hq1 ⟨q2, c2⟩ hq2 heq
        simp only [Sprev, Finset.mem_filter] at hq1 hq2
        have h1 : q1.val + 1 = i.val := hq1.2
        have h2 : q2.val + 1 = i.val := hq2.2
        exact Prod.ext (Fin.ext (Nat.add_right_cancel (h1.trans h2.symm))) heq
      · intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        refine ⟨(⟨i.val - 1, by omega⟩, c'), ?_, rfl⟩
        simp only [Sprev, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, hc'.2⟩, by omega⟩
        unfold IsNbr
        rcases hc'.1 with rfl | h2
        · right; left; exact ⟨rfl, Or.inr (by change i.val - 1 + 1 = i.val; omega)⟩
        · right; right; exact ⟨Or.inr (by change i.val - 1 + 1 = i.val; omega), h2⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨qi, qc⟩ hq
      simp only [Sprev, Finset.mem_filter] at hq
      have h2 : qi.val + 1 = i.val := hq.2
      omega
  have hnext : Snext.card =
      if h : i.val + 1 < n then degCrossNat (rows i).val (rows ⟨i.val + 1, by omega⟩).val c.val else 0 := by
    split_ifs with hi
    · rw [degCrossNat_eq_card]
      apply Finset.card_bij (fun q _ => q.2)
      · rintro ⟨qi, qc⟩ hq
        simp only [Snext, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hqi : qi = ⟨i.val + 1, by omega⟩ := Fin.ext (by
          change qi.val = i.val + 1
          have h2 : i.val + 1 = qi.val := hq.2
          omega)
        have hf := hq.1.2
        simp only [f, hqi] at hf
        refine ⟨?_, hf⟩
        have hnb := hq.1.1
        unfold IsNbr at hnb
        simp only at hnb
        rcases hnb with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
        · have h1v := congrArg Fin.val h1; omega
        · exact Or.inl h2.symm
        · exact Or.inr h2
      · rintro ⟨q1, c1⟩ hq1 ⟨q2, c2⟩ hq2 heq
        simp only [Snext, Finset.mem_filter] at hq1 hq2
        have h1 : i.val + 1 = q1.val := hq1.2
        have h2 : i.val + 1 = q2.val := hq2.2
        exact Prod.ext (Fin.ext (h1.symm.trans h2)) heq
      · intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        refine ⟨(⟨i.val + 1, by omega⟩, c'), ?_, rfl⟩
        simp only [Snext, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, hc'.2⟩, trivial⟩
        unfold IsNbr
        rcases hc'.1 with rfl | h2
        · right; left; exact ⟨rfl, Or.inl (by change i.val + 1 = i.val + 1; rfl)⟩
        · right; right; exact ⟨Or.inl (by change i.val + 1 = i.val + 1; rfl), h2⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨qi, qc⟩ hq
      simp only [Snext, Finset.mem_filter] at hq
      have h2 : i.val + 1 = qi.val := hq.2
      omega
  rw [hprev, hsame, hnext]


/-! ### Canonical color permutation for rows -/

lemma canonPermT_lt_raw : natAll (fun x => decide (canonPermT.g 128 x < 256)) 256 = true := by
  decide +kernel

lemma canonPermT_lt (x : Fin 256) : canonPermT.g 128 x.val < 256 :=
  of_decide_eq_true (natAll_spec _ 256 canonPermT_lt_raw x.val x.isLt)

lemma canonRows_lt_256_raw : natAll (fun cr => decide (canonRowsT.g 8 cr < 256)) 15 = true := by
  decide +kernel

lemma canonRows_lt_256 (cr : Fin 15) : canonRowsT.g 8 cr.val < 256 :=
  of_decide_eq_true (natAll_spec _ 15 canonRows_lt_256_raw cr.val cr.isLt)

def canonRowFin (cr : Fin 15) : Fin 256 := ⟨canonRowsT.g 8 cr.val, canonRows_lt_256 cr⟩
def permFn (perm : Fin 256) (v : Fin 4) : Fin 4 := rowCol perm v

def canonPermOk (r : Nat) : Bool :=
  let p := canonPermT.g 128 r
  let ri := r2InfoT.g 128 r
  let cr := ri &&& 15
  let crRow := canonRowsT.g 8 cr
  decide (cr < 15) &&
  natAll (fun x => natAll (fun y =>
    if ((p >>> (2 * x)) &&& 3) == ((p >>> (2 * y)) &&& 3) then x == y else true) 4) 4 &&
  natAll (fun c =>
    let v := (r >>> (2 * c)) &&& 3
    ((p >>> (2 * v)) &&& 3) == ((crRow >>> (2 * c)) &&& 3)) 4 &&
  natAll (fun c => degSameNat r c == ((ri >>> (4 + 2 * c)) &&& 3)) 4

lemma canonPermOk_all : natAll canonPermOk 256 = true := by decide +kernel

lemma canonPerm_spec (r : Fin 256) :
    let p : Fin 256 := ⟨canonPermT.g 128 r.val, canonPermT_lt r⟩
    let cr := r2InfoT.g 128 r.val &&& 15
    cr < 15 ∧
    Function.Injective (permFn p) ∧
    (∀ c : Fin 4, (permFn p (rowCol r c)).val = ((canonRowsT.g 8 cr) >>> (2 * c.val)) &&& 3) ∧
    (∀ c : Fin 4, degSameNat r.val c.val = ((r2InfoT.g 128 r.val) >>> (4 + 2 * c.val)) &&& 3) := by
  have h := natAll_spec canonPermOk 256 canonPermOk_all r.val r.isLt
  unfold canonPermOk at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hcr, hinj⟩, hmap⟩, hdeg⟩
  refine ⟨of_decide_eq_true hcr, ?_, ?_, ?_⟩
  · intro x y hxy
    have hx := natAll_spec _ 4 hinj x.val x.isLt
    have hy := natAll_spec _ 4 hx y.val y.isLt
    have hv : ((canonPermT.g 128 r.val >>> (2 * x.val)) &&& 3) =
              ((canonPermT.g 128 r.val >>> (2 * y.val)) &&& 3) := by
      simpa [permFn, rowCol, Fin.ext_iff] using hxy
    simp only [hv, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hy
    exact Fin.ext hy
  · intro c
    have hc := natAll_spec _ 4 hmap c.val c.isLt
    simp only [beq_iff_eq] at hc
    simpa [permFn, rowCol] using hc
  · intro c
    have hc := natAll_spec _ 4 hdeg c.val c.isLt
    simp only [beq_iff_eq] at hc
    exact hc

lemma perm_preserves_degSame (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (r1 r2 : Fin 256) (h : ∀ c : Fin 4, rowCol r2 c = p (rowCol r1 c)) (c : Fin 4) :
    degSameNat r2.val c.val = degSameNat r1.val c.val := by
  rw [degSameNat_eq_card, degSameNat_eq_card]
  congr 1; ext c'
  simp [h, hp.eq_iff]

lemma perm_preserves_degCross (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (a1 b1 a2 b2 : Fin 256)
    (ha : ∀ c : Fin 4, rowCol a2 c = p (rowCol a1 c))
    (hb : ∀ c : Fin 4, rowCol b2 c = p (rowCol b1 c)) (c : Fin 4) :
    degCrossNat a2.val b2.val c.val = degCrossNat a1.val b1.val c.val := by
  rw [degCrossNat_eq_card, degCrossNat_eq_card]
  congr 1; ext c'
  simp [ha, hb, hp.eq_iff]

/-! ### Part 2: Exact 39-State Minimal DFA and Exact Counting -/

lemma minTransT_lt_raw :
    natAll (fun q => natAll (fun m => decide (minTransT.g 512 (q * 16 + m) < 39)) 16) 39 = true := by
  decide +kernel

lemma minTransT_lt (q : Fin 39) (m : Fin 16) : minTransT.g 512 (q.val * 16 + m.val) < 39 :=
  of_decide_eq_true (natAll_spec _ 16 (natAll_spec _ 39 minTransT_lt_raw q.val q.isLt) m.val m.isLt)

def minTrans (q : Fin 39) (m : Fin 16) : Fin 39 :=
  ⟨minTransT.g 512 (q.val * 16 + m.val), minTransT_lt q m⟩

def minAcc (q : Fin 39) : Bool := minAccBits.testBit q.val
def minPar (q : Fin 39) : Bool := minParBits.testBit q.val

def dfaRunAux : (n : ℕ) → (Fin n → Fin 16) → Fin 39
  | 0, _ => 0
  | n + 1, M => minTrans (dfaRunAux n (fun i => M i.castSucc)) (M (Fin.last n))

def dfaAccepts {n : ℕ} (M : Fin n → Fin 16) : Prop :=
  minAcc (dfaRunAux n M) = true

instance instDecidableDfaAccepts {n : ℕ} (M : Fin n → Fin 16) : Decidable (dfaAccepts M) :=
  inferInstanceAs (Decidable (minAcc (dfaRunAux n M) = true))

def stateCount (n : ℕ) (q : Fin 39) : ℕ :=
  (Finset.univ.filter (fun M : Fin n → Fin 16 => dfaRunAux n M = q)).card

def vecStep (v : Fin 39 → ℕ) (q : Fin 39) : ℕ :=
  ∑ q' : Fin 39, ∑ m : Fin 16, if minTrans q' m = q then v q' else 0

def vecN : ℕ → Fin 39 → ℕ
  | 0 => fun q => if q = 0 then 1 else 0
  | n + 1 => vecStep (vecN n)

lemma stateCount_eq_vecN (n : ℕ) : stateCount n = vecN n := by
  induction n with
  | zero =>
    funext q
    simp only [stateCount, vecN]
    by_cases hq : q = 0
    · subst hq
      have hcard : (Finset.univ.filter (fun M : Fin 0 → Fin 16 => dfaRunAux 0 M = 0)).card = 1 := by
        simp [dfaRunAux]
      rw [hcard, if_pos rfl]
    · have hemp : Finset.univ.filter (fun M : Fin 0 → Fin 16 => dfaRunAux 0 M = q) = ∅ := by
        ext M; simp [dfaRunAux, Ne.symm hq]
      rw [hemp, Finset.card_empty, if_neg hq]
  | succ n ih =>
    funext q
    simp only [vecN, vecStep, ← ih, stateCount]
    let e : (Fin (n + 1) → Fin 16) ≃ (Fin n → Fin 16) × Fin 16 :=
      ⟨fun M => (fun i => M i.castSucc, M (Fin.last n)),
       fun p => Fin.snoc p.1 p.2,
       fun M => by
         funext i
         refine Fin.lastCases ?_ ?_ i
         · simp
         · intro j; simp,
       fun ⟨M, m⟩ => by
         ext i
         · simp
         · simp⟩
    have hcard :
        (Finset.univ.filter (fun M : Fin (n + 1) → Fin 16 => dfaRunAux (n + 1) M = q)).card =
        (Finset.univ.filter (fun p : (Fin n → Fin 16) × Fin 16 =>
          minTrans (dfaRunAux n p.1) p.2 = q)).card := by
      apply Finset.card_bij (fun M _ => e M)
      · intro M hM
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        exact hM
      · intro M1 _ M2 _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [dfaRunAux, e] using hp
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    have hsum :
        ∀ M : Fin n → Fin 16,
          (∑ m : Fin 16, if minTrans (dfaRunAux n M) m = q then 1 else 0) =
          ∑ q' : Fin 39, if dfaRunAux n M = q' then
            ∑ m : Fin 16, if minTrans q' m = q then 1 else 0 else 0 := by
      intro M
      rw [Finset.sum_ite_eq Finset.univ (dfaRunAux n M)]
      simp
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp

def dfaCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Fin n → Fin 16 => dfaAccepts M)).card

lemma dfaCount_eq_sum_vecN (n : ℕ) :
    dfaCount n = ∑ q : Fin 39, if minAcc q then vecN n q else 0 := by
  unfold dfaCount
  have hpart :
      (Finset.univ.filter (fun M : Fin n → Fin 16 => dfaAccepts M)).card =
      ∑ q : Fin 39, if minAcc q then stateCount n q else 0 := by
    rw [Finset.card_filter]
    have h1 : ∀ M : Fin n → Fin 16,
        (if dfaAccepts M then 1 else 0) =
        ∑ q : Fin 39, if minAcc q then (if dfaRunAux n M = q then 1 else 0) else 0 := by
      intro M
      have : ∑ q : Fin 39, (if minAcc q then (if dfaRunAux n M = q then 1 else 0) else 0) =
          ∑ q : Fin 39, if dfaRunAux n M = q then (if minAcc q then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> rfl
      rw [this, Finset.sum_ite_eq Finset.univ (dfaRunAux n M)]
      by_cases hm : minAcc (dfaRunAux n M) = true <;> simp [dfaAccepts, hm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [stateCount, Finset.card_filter]
    · simp
  rw [hpart, stateCount_eq_vecN]

def rejCount (n : ℕ) : ℕ :=
  ∑ q : Fin 39, if minAcc q = false then vecN n q else 0

lemma dfaCount_add_rejCount (n : ℕ) : dfaCount n + rejCount n = 16 ^ n := by
  rw [dfaCount_eq_sum_vecN, rejCount, ← Finset.sum_add_distrib]
  have hsum : (∑ q : Fin 39, ((if minAcc q = true then vecN n q else 0) +
      (if minAcc q = false then vecN n q else 0))) = ∑ q : Fin 39, vecN n q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    cases minAcc q <;> simp
  rw [hsum]
  simp_rw [← stateCount_eq_vecN, stateCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ M : Fin n → Fin 16, (∑ q : Fin 39, if dfaRunAux n M = q then 1 else 0) = 1 := by
    intro M
    rw [Finset.sum_ite_eq Finset.univ (dfaRunAux n M)]
    simp
  simp [h1]


def vecStepNat (v : Nat → Nat) (q : Nat) : Nat :=
  natSum (fun q' =>
    natSum (fun m => if minTransT.g 512 (q' * 16 + m) == q then v q' else 0) 16) 39

lemma vecStep_eq_vecStepNat (v : Fin 39 → ℕ) (vn : Nat → Nat)
    (hv : ∀ q : Fin 39, v q = vn q.val) (q : Fin 39) :
    vecStep v q = vecStepNat vn q.val := by
  unfold vecStep vecStepNat
  rw [sum_fin_eq_natSum]
  refine natSum_congr _ _ 39 fun q' hq' => ?_
  simp only [hq', ↓reduceDIte]
  rw [sum_fin_eq_natSum]
  refine natSum_congr _ _ 16 fun m hm => ?_
  simp only [hm, ↓reduceDIte]
  have h1 : (minTrans ⟨q', hq'⟩ ⟨m, hm⟩ = q) ↔ (minTransT.g 512 (q' * 16 + m) == q.val) = true := by
    simp [minTrans, Fin.ext_iff]
  rw [hv ⟨q', hq'⟩]
  by_cases hc : minTrans ⟨q', hq'⟩ ⟨m, hm⟩ = q
  · rw [if_pos hc, if_pos (h1.mp hc)]
  · rw [if_neg hc, if_neg (mt h1.mpr hc)]

def vec5NonSinkNat (q : Nat) : Nat :=
  if q == 17 then 3234
  else if q == 15 || q == 18 || q == 19 || q == 21 ||
          q == 22 || q == 24 || q == 33 || q == 34 then 392
  else 0

def vec5NonSink (q : Fin 39) : ℕ := vec5NonSinkNat q.val

def v1T : T := T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x1)) (T.N (T.L 0x1) (T.L 0x1))) (T.N (T.N (T.L 0x1) (T.L 0x1)) (T.N (T.L 0x1) (T.L 0x1)))) (T.N (T.N (T.N (T.L 0x1) (T.L 0x1)) (T.N (T.L 0x1) (T.L 0x1))) (T.N (T.N (T.L 0x2) (T.L 0x1)) (T.N (T.L 0x1) (T.L 0x1))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))
def v1Fn (q : Fin 39) : ℕ := v1T.g 32 q.val
def v2T : T := T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x8))))) (T.N (T.N (T.N (T.N (T.L 0x93) (T.L 0x2e)) (T.N (T.L 0x6) (T.L 0x8))) (T.N (T.N (T.L 0x1) (T.L 0x4)) (T.N (T.L 0x6) (T.L 0x1)))) (T.N (T.N (T.N (T.L 0x5) (T.L 0x2)) (T.N (T.L 0x2) (T.L 0x3))) (T.N (T.N (T.L 0x2) (T.L 0x3)) (T.N (T.L 0x2) (T.L 0x1)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x1) (T.L 0x4)) (T.N (T.L 0x2) (T.L 0x1))) (T.N (T.N (T.L 0x1) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))
def v2Fn (q : Fin 39) : ℕ := v2T.g 32 q.val
def v3T : T := T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x19))))) (T.N (T.N (T.N (T.N (T.L 0xe46) (T.L 0xec)) (T.N (T.L 0x18) (T.L 0x18))) (T.N (T.N (T.L 0x0) (T.L 0x19)) (T.N (T.L 0x18) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x19) (T.L 0x0)) (T.N (T.L 0x1) (T.L 0x1))) (T.N (T.N (T.L 0x1) (T.L 0x1)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x19)) (T.N (T.L 0x18) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x3)) (T.N (T.L 0x3) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))
def v3Fn (q : Fin 39) : ℕ := v3T.g 32 q.val
def v4T : T := T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x62))))) (T.N (T.N (T.N (T.N (T.L 0xf9bc) (T.L 0x334)) (T.N (T.L 0x62) (T.L 0x62))) (T.N (T.N (T.L 0x0) (T.L 0x62)) (T.N (T.L 0x62) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x62) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x62)) (T.N (T.L 0x62) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))
def v4Fn (q : Fin 39) : ℕ := v4T.g 32 q.val
def v5T : T := T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x188))))) (T.N (T.N (T.N (T.N (T.L 0xfe71e) (T.L 0xca2)) (T.N (T.L 0x188) (T.L 0x188))) (T.N (T.N (T.L 0x0) (T.L 0x188)) (T.N (T.L 0x188) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x188) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x188)) (T.N (T.L 0x188) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))
def v5Fn (q : Fin 39) : ℕ := v5T.g 32 q.val

lemma v1_check : natAll (fun q => vecStepNat (fun q' => if q' == 0 then 1 else 0) q == v1T.g 32 q) 39 = true := by decide +kernel
lemma v2_check : natAll (fun q => vecStepNat (v1T.g 32) q == v2T.g 32 q) 39 = true := by decide +kernel
lemma v3_check : natAll (fun q => vecStepNat (v2T.g 32) q == v3T.g 32 q) 39 = true := by decide +kernel
lemma v4_check : natAll (fun q => vecStepNat (v3T.g 32) q == v4T.g 32 q) 39 = true := by decide +kernel
lemma v5_check : natAll (fun q => vecStepNat (v4T.g 32) q == v5T.g 32 q) 39 = true := by decide +kernel

lemma vecN_1_eq : vecN 1 = v1Fn := by
  funext q
  change vecStep (vecN 0) q = v1T.g 32 q.val
  have h0 : ∀ q' : Fin 39, vecN 0 q' = if q'.val == 0 then 1 else 0 := by
    intro q'
    unfold vecN
    by_cases hq : q' = 0
    · subst hq; rfl
    · have hv : (q'.val == 0) = false := beq_false_of_ne (fun he => hq (Fin.ext he))
      rw [if_neg hq, hv]; rfl
  rw [vecStep_eq_vecStepNat (vecN 0) (fun q' => if q' == 0 then 1 else 0) h0 q]
  exact beq_iff_eq.mp (natAll_spec _ 39 v1_check q.val q.isLt)

lemma vecN_2_eq : vecN 2 = v2Fn := by
  funext q; change vecStep (vecN 1) q = v2T.g 32 q.val; rw [vecN_1_eq]
  rw [vecStep_eq_vecStepNat v1Fn (v1T.g 32) (fun _ => rfl) q]
  exact beq_iff_eq.mp (natAll_spec _ 39 v2_check q.val q.isLt)

lemma vecN_3_eq : vecN 3 = v3Fn := by
  funext q; change vecStep (vecN 2) q = v3T.g 32 q.val; rw [vecN_2_eq]
  rw [vecStep_eq_vecStepNat v2Fn (v2T.g 32) (fun _ => rfl) q]
  exact beq_iff_eq.mp (natAll_spec _ 39 v3_check q.val q.isLt)

lemma vecN_4_eq : vecN 4 = v4Fn := by
  funext q; change vecStep (vecN 3) q = v4T.g 32 q.val; rw [vecN_3_eq]
  rw [vecStep_eq_vecStepNat v3Fn (v3T.g 32) (fun _ => rfl) q]
  exact beq_iff_eq.mp (natAll_spec _ 39 v4_check q.val q.isLt)

lemma vecN_5_eq : vecN 5 = v5Fn := by
  funext q; change vecStep (vecN 4) q = v5T.g 32 q.val; rw [vecN_4_eq]
  rw [vecStep_eq_vecStepNat v4Fn (v4T.g 32) (fun _ => rfl) q]
  exact beq_iff_eq.mp (natAll_spec _ 39 v5_check q.val q.isLt)

lemma dfaCount_sum_nat (v : Fin 39 → ℕ) (vn : Nat → Nat) (hv : ∀ q : Fin 39, v q = vn q.val) :
    (∑ q : Fin 39, if minAcc q then v q else 0) =
    natSum (fun q => if minAccBits.testBit q then vn q else 0) 39 := by
  rw [sum_fin_eq_natSum]
  refine natSum_congr _ _ 39 fun q hq => ?_
  simp only [hq, ↓reduceDIte, minAcc, hv ⟨q, hq⟩]

lemma dfaCount_1 : dfaCount 1 = 8 := by
  rw [dfaCount_eq_sum_vecN, vecN_1_eq, dfaCount_sum_nat v1Fn (v1T.g 32) (fun _ => rfl)]; decide +kernel
lemma dfaCount_2 : dfaCount 2 = 180 := by
  rw [dfaCount_eq_sum_vecN, vecN_2_eq, dfaCount_sum_nat v2Fn (v2T.g 32) (fun _ => rfl)]; decide +kernel
lemma dfaCount_3 : dfaCount 3 = 3760 := by
  rw [dfaCount_eq_sum_vecN, vecN_3_eq, dfaCount_sum_nat v3Fn (v3T.g 32) (fun _ => rfl)]; decide +kernel
lemma dfaCount_4 : dfaCount 4 = 64324 := by
  rw [dfaCount_eq_sum_vecN, vecN_4_eq, dfaCount_sum_nat v4Fn (v4T.g 32) (fun _ => rfl)]; decide +kernel

lemma minTrans_sink_raw : natAll (fun m => minTransT.g 512 (16 * 16 + m) == 16) 16 = true := by decide +kernel
lemma minTrans_sink (m : Fin 16) : minTrans ⟨16, by omega⟩ m = ⟨16, by omega⟩ :=
  Fin.ext (beq_iff_eq.mp (natAll_spec _ 16 minTrans_sink_raw m.val m.isLt))

lemma minAcc_sink : minAcc ⟨16, by omega⟩ = true := by decide +kernel

lemma vecN_5_nonSink_raw : natAll (fun q => if q == 16 then true else v5T.g 32 q == vec5NonSinkNat q) 39 = true := by
  decide +kernel

lemma vecN_5_nonSink (q : Fin 39) (hq : q ≠ ⟨16, by omega⟩) : vecN 5 q = vec5NonSink q := by
  rw [vecN_5_eq]
  have h := natAll_spec _ 39 vecN_5_nonSink_raw q.val q.isLt
  have hne : (q.val == 16) = false := beq_false_of_ne (fun he => hq (Fin.ext he))
  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
  exact h

lemma vecStep_5_nonSink_raw :
    natAll (fun q => if q == 16 then true else
      vecStepNat (fun q' => if q' == 16 then 0 else vec5NonSinkNat q') q == 4 * vec5NonSinkNat q) 39 = true := by
  decide +kernel

lemma vecStep_5_nonSink (q : Fin 39) (hq : q ≠ ⟨16, by omega⟩) :
    (∑ q' : Fin 39, ∑ m : Fin 16,
      if minTrans q' m = q then (if q' = ⟨16, by omega⟩ then 0 else vec5NonSink q') else 0) =
    4 * vec5NonSink q := by
  change vecStep (fun q' => if q' = ⟨16, by omega⟩ then 0 else vec5NonSink q') q = 4 * vec5NonSinkNat q.val
  have hv : ∀ q' : Fin 39, (if q' = ⟨16, by omega⟩ then 0 else vec5NonSink q') =
      if q'.val == 16 then 0 else vec5NonSinkNat q'.val := by
    intro q'
    by_cases h16 : q' = ⟨16, by omega⟩
    · subst h16; rfl
    · have hne : (q'.val == 16) = false := beq_false_of_ne (fun he => h16 (Fin.ext he))
      rw [if_neg h16, hne]; rfl
  rw [vecStep_eq_vecStepNat _ (fun q' => if q' == 16 then 0 else vec5NonSinkNat q') hv q]
  have h := natAll_spec _ 39 vecStep_5_nonSink_raw q.val q.isLt
  have hne : (q.val == 16) = false := beq_false_of_ne (fun he => hq (Fin.ext he))
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  exact beq_iff_eq.mp h

lemma vecN_ge_5 (k : ℕ) : ∀ q : Fin 39, q ≠ ⟨16, by omega⟩ →
    vecN (5 + k) q = 4 ^ k * vec5NonSink q := by
  induction k with
  | zero => intro q hq; simpa using vecN_5_nonSink q hq
  | succ k ih =>
    intro q hq
    change vecStep (vecN (5 + k)) q = 4 ^ (k + 1) * vec5NonSink q
    unfold vecStep
    have hrewrite :
        (∑ q' : Fin 39, ∑ m : Fin 16, if minTrans q' m = q then vecN (5 + k) q' else 0) =
        ∑ q' : Fin 39, ∑ m : Fin 16,
          if minTrans q' m = q then
            4 ^ k * (if q' = ⟨16, by omega⟩ then 0 else vec5NonSink q')
          else 0 := by
      refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hq' : q' = ⟨16, by omega⟩
      · subst hq'
        rw [minTrans_sink m]
        have hne : (⟨16, by omega⟩ : Fin 39) ≠ q := Ne.symm hq
        rw [if_neg hne, if_neg hne]
      · rw [if_neg hq', ih q' hq']
    rw [hrewrite]
    have hpull :
        (∑ q' : Fin 39, ∑ m : Fin 16,
          if minTrans q' m = q then
            4 ^ k * (if q' = ⟨16, by omega⟩ then 0 else vec5NonSink q')
          else 0) =
        4 ^ k * (∑ q' : Fin 39, ∑ m : Fin 16,
          if minTrans q' m = q then
            (if q' = ⟨16, by omega⟩ then 0 else vec5NonSink q')
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hpull, vecStep_5_nonSink q hq]
    ring


lemma sum_rej_vec5 : (∑ q : Fin 39, if minAcc q = false then vec5NonSink q else 0) = 4802 := by
  rw [sum_fin_eq_natSum]
  have hcongr : natSum (fun k => if h : k < 39 then (if minAcc ⟨k, h⟩ = false then vec5NonSink ⟨k, h⟩ else 0) else 0) 39 =
      natSum (fun k => if minAccBits.testBit k == false then vec5NonSinkNat k else 0) 39 :=
    natSum_congr _ _ 39 fun k hk => by
      simp only [hk, ↓reduceDIte, minAcc, vec5NonSink]
      by_cases hb : minAccBits.testBit k = false <;> simp [hb]
  rw [hcongr]
  decide +kernel

lemma rejCount_ge_5 (n : ℕ) (hn : 4 < n) : rejCount n = 2401 * 2 ^ (2 * n - 9) := by
  have hsub : n = 5 + (n - 5) := by omega
  rw [hsub]
  unfold rejCount
  have hrew :
      (∑ q : Fin 39, if minAcc q = false then vecN (5 + (n - 5)) q else 0) =
      ∑ q : Fin 39, if minAcc q = false then 4 ^ (n - 5) * vec5NonSink q else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hacc
    · have hne : q ≠ ⟨16, by omega⟩ := by
        intro heq; rw [heq, minAcc_sink] at hacc; exact Bool.noConfusion hacc
      exact vecN_ge_5 (n - 5) q hne
    · rfl
  rw [hrew]
  have hpull :
      (∑ q : Fin 39, if minAcc q = false then 4 ^ (n - 5) * vec5NonSink q else 0) =
      4 ^ (n - 5) * ∑ q : Fin 39, if minAcc q = false then vec5NonSink q else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [hpull, sum_rej_vec5]
  have hpow : 4 ^ (n - 5) * 4802 = 2401 * 2 ^ (2 * (5 + (n - 5)) - 9) := by
    have h4 : (4 : ℕ) ^ (n - 5) = 2 ^ (2 * (n - 5)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have hexp : 2 * (5 + (n - 5)) - 9 = 2 * (n - 5) + 1 := by omega
    rw [h4, hexp, pow_succ]
    ring
  exact hpow

lemma dfaCount_ge_5_int (n : ℕ) (hn : 4 < n) :
    (dfaCount n : ℤ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9) := by
  have h := dfaCount_add_rejCount n
  rw [rejCount_ge_5 n hn] at h
  have hz : ((dfaCount n + 2401 * 2 ^ (2 * n - 9) : ℕ) : ℤ) = ((16 ^ n : ℕ) : ℤ) :=
    congrArg Nat.cast h
  push_cast at hz
  linarith

/-! ### Generating function consequence from exact values of a n -/

lemma coeff_A_mul_X (n : ℕ) :
    (PowerSeries.coeff n) (A * X) = if 1 ≤ n then (PowerSeries.coeff (n - 1)) A else 0 := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul]
    simp [PowerSeries.coeff_X]
  | succ k =>
    have h := PowerSeries.coeff_mul_X_pow A 1 k
    simp only [pow_one, Nat.add_sub_cancel, show 1 ≤ k + 1 by omega, ↓reduceIte] at h ⊢
    exact h

lemma coeff_A_mul_X_sq (n : ℕ) :
    (PowerSeries.coeff n) (A * X ^ 2) = if 2 ≤ n then (PowerSeries.coeff (n - 2)) A else 0 := by
  match n with
  | 0 =>
    rw [PowerSeries.coeff_mul]
    simp [PowerSeries.coeff_X_pow]
  | 1 =>
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
    have h1 : (A * X ^ 2 : PowerSeries ℚ) = (A * X) * X ^ 1 := by ring
    rw [h1]
    have h2 := PowerSeries.coeff_mul_X_pow (A * X) 1 0
    simp only [zero_add] at h2
    rw [h2, coeff_A_mul_X 0]
    simp
  | k + 2 =>
    have h := PowerSeries.coeff_mul_X_pow A 2 k
    simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel] at h ⊢
    exact h

lemma main_of_a_eq_dfaCount (ha : ∀ n : ℕ, 1 ≤ n → a n = dfaCount n) :
    A * ((1 - 4 * X) * (1 - 16 * X)) =
      2 * X * (4 + 10 * X + 336 * X ^ 2 + 322 * X ^ 3 - 1033 * X ^ 4 - 368 * X ^ 5) ∧
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9) := by
  have hclosed : ∀ n : ℕ, 4 < n → (a n : ℤ) = 16 ^ n - 2401 * 2 ^ (2 * n - 9) := by
    intro n hn
    rw [ha n (by omega), dfaCount_ge_5_int n hn]
  refine ⟨?_, hclosed⟩
  have hAcoeff : ∀ n : ℕ, (PowerSeries.coeff n) A = if 1 ≤ n then (a n : ℚ) else 0 := by
    intro n; simp [A]
  have hrec : ∀ k : ℕ,
      (a (k + 7) : ℚ) - 20 * (a (k + 6) : ℚ) + 64 * (a (k + 5) : ℚ) = 0 := by
    intro k
    have h0 : (a (k + 7) : ℚ) = (16 : ℚ) ^ (k + 7) - 2401 * (2 : ℚ) ^ (2 * (k + 7) - 9) := by
      exact_mod_cast hclosed (k + 7) (by omega)
    have h1 : (a (k + 6) : ℚ) = (16 : ℚ) ^ (k + 6) - 2401 * (2 : ℚ) ^ (2 * (k + 6) - 9) := by
      exact_mod_cast hclosed (k + 6) (by omega)
    have h2 : (a (k + 5) : ℚ) = (16 : ℚ) ^ (k + 5) - 2401 * (2 : ℚ) ^ (2 * (k + 5) - 9) := by
      exact_mod_cast hclosed (k + 5) (by omega)
    rw [h0, h1, h2]
    have he0 : 2 * (k + 7) - 9 = (2 * k + 1) + 4 := by omega
    have he1 : 2 * (k + 6) - 9 = (2 * k + 1) + 2 := by omega
    have he2 : 2 * (k + 5) - 9 = 2 * k + 1 := by omega
    rw [he0, he1, he2]
    ring
  have ha1 : (a 1 : ℚ) = 8 := by rw [ha 1 (by omega), dfaCount_1]; norm_num
  have ha2 : (a 2 : ℚ) = 180 := by rw [ha 2 (by omega), dfaCount_2]; norm_num
  have ha3 : (a 3 : ℚ) = 3760 := by rw [ha 3 (by omega), dfaCount_3]; norm_num
  have ha4 : (a 4 : ℚ) = 64324 := by rw [ha 4 (by omega), dfaCount_4]; norm_num
  have ha5 : (a 5 : ℚ) = 1043774 := by
    have : (a 5 : ℤ) = 1043774 := by rw [hclosed 5 (by omega)]; norm_num
    exact_mod_cast this
  have ha6 : (a 6 : ℚ) = 16758008 := by
    have : (a 6 : ℤ) = 16758008 := by rw [hclosed 6 (by omega)]; norm_num
    exact_mod_cast this
  have hD : ((1 - 4 * X) * (1 - 16 * X) : PowerSeries ℚ) = 1 - C 20 * X + C 64 * X ^ 2 := by
    simp only [map_ofNat]; ring
  have hN :
      (2 * X * (4 + 10 * X + 336 * X ^ 2 + 322 * X ^ 3 - 1033 * X ^ 4 - 368 * X ^ 5) : PowerSeries ℚ) =
      C 8 * X + C 20 * X ^ 2 + C 672 * X ^ 3 + C 644 * X ^ 4 - C 2066 * X ^ 5 - C 736 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  have hLHS :
      (PowerSeries.coeff n) (A * (1 - C 20 * X + C 64 * X ^ 2)) =
      (PowerSeries.coeff n) A -
      (if 1 ≤ n then 20 * (PowerSeries.coeff (n - 1)) A else 0) +
      (if 2 ≤ n then 64 * (PowerSeries.coeff (n - 2)) A else 0) := by
    have hmul : A * (1 - C 20 * X + C 64 * X ^ 2) = A - C 20 * (A * X) + C 64 * (A * X ^ 2) := by ring
    rw [hmul, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_A_mul_X, coeff_A_mul_X_sq]
    split_ifs <;> ring
  have hRHS :
      (PowerSeries.coeff n) (C 8 * X + C 20 * X ^ 2 + C 672 * X ^ 3 + C 644 * X ^ 4 - C 2066 * X ^ 5 - C 736 * X ^ 6) =
      (if n = 1 then (8 : ℚ) else 0) + (if n = 2 then 20 else 0) + (if n = 3 then 672 else 0) +
      (if n = 4 then 644 else 0) - (if n = 5 then 2066 else 0) - (if n = 6 then 736 else 0) := by
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num
  rw [hLHS, hRHS]
  match n with
  | 0 => simp [hAcoeff]
  | 1 => simp [hAcoeff, ha1]
  | 2 => simp [hAcoeff, ha1, ha2]; norm_num
  | 3 => simp [hAcoeff, ha1, ha2, ha3]; norm_num
  | 4 => simp [hAcoeff, ha2, ha3, ha4]; norm_num
  | 5 => simp [hAcoeff, ha3, ha4, ha5]; norm_num
  | 6 => simp [hAcoeff, ha4, ha5, ha6]; norm_num
  | k + 7 =>
    simp only [show 1 ≤ k + 7 by omega, show 2 ≤ k + 7 by omega,
      show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show 1 ≤ k + 6 by omega, show 1 ≤ k + 5 by omega, hAcoeff, ↓reduceIte]
    have hne : k + 7 ≠ 1 ∧ k + 7 ≠ 2 ∧ k + 7 ≠ 3 ∧ k + 7 ≠ 4 ∧ k + 7 ≠ 5 ∧ k + 7 ≠ 6 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
    linarith [hrec k]


/-! ### Part 4A: Pure Graph-Theoretic Upper Bound (Boundary-Cycle Handshaking) -/

def Forbidden {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin 16) : Prop :=
  Odd (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (M p.1) p.2 = true)).card ∧
  (∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n →
    maskBit (M i) 1 = true ∧ maskBit (M i) 2 = true) ∧
  (maskBit (M ⟨0, by omega⟩) 0 = true ∨ maskBit (M ⟨0, by omega⟩) 1 = true ∨
    maskBit (M ⟨1, by omega⟩) 0 = true) ∧
  (maskBit (M ⟨0, by omega⟩) 2 = true ∨ maskBit (M ⟨0, by omega⟩) 3 = true ∨
    maskBit (M ⟨1, by omega⟩) 3 = true) ∧
  (maskBit (M ⟨n - 1, by omega⟩) 0 = true ∨ maskBit (M ⟨n - 1, by omega⟩) 1 = true ∨
    maskBit (M ⟨n - 2, by omega⟩) 0 = true) ∧
  (maskBit (M ⟨n - 1, by omega⟩) 2 = true ∨ maskBit (M ⟨n - 1, by omega⟩) 3 = true ∨
    maskBit (M ⟨n - 2, by omega⟩) 3 = true)

lemma Forbidden.hflip {n : ℕ} {hn : 3 ≤ n} {M : Fin n → Fin 16} (h : Forbidden hn M) :
    Forbidden hn (fun i => revMask (M i)) := by
  rcases h with ⟨hodd, hint, htl, htr, hbl, hbr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard :
        (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (revMask (M p.1)) p.2 = true)).card =
        (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
      apply Finset.card_bij (fun p _ => hflipCoord p)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskBit_revMask] at hp ⊢
        exact hp
      · intro p1 _ p2 _ heq
        have h' := congrArg hflipCoord heq; simpa [hflipCoord_invol] using h'
      · rintro ⟨i, ⟨c, hc⟩⟩ hp
        refine ⟨hflipCoord (i, ⟨c, hc⟩), ?_, hflipCoord_invol _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskBit_revMask, hflipCoord] at hp ⊢
        have hc' : (⟨3 - (3 - c), by omega⟩ : Fin 4) = ⟨c, hc⟩ := Fin.ext (by dsimp; omega)
        simpa [hc'] using hp
    rwa [hcard]
  · intro i hi1 hi2
    have ⟨h1, h2⟩ := hint i hi1 hi2
    simp only [maskBit_revMask]
    exact ⟨h2, h1⟩
  · simp only [maskBit_revMask]
    rcases htr with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · simp only [maskBit_revMask]
    rcases htl with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · simp only [maskBit_revMask]
    rcases hbr with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · simp only [maskBit_revMask]
    rcases hbl with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

lemma Forbidden.vflip {n : ℕ} {hn : 3 ≤ n} {M : Fin n → Fin 16} (h : Forbidden hn M) :
    Forbidden hn (fun i : Fin n => M ⟨n - 1 - i.val, by omega⟩) := by
  rcases h with ⟨hodd, hint, htl, htr, hbl, hbr⟩
  have he0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have he1 : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
  have he2 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp)
  have he3 : (⟨n - 1 - (n - 2), by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard :
        (Finset.univ.filter (fun p : Fin n × Fin 4 =>
          maskBit (M ⟨n - 1 - p.1.val, by omega⟩) p.2 = true)).card =
        (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
      apply Finset.card_bij (fun p _ => vflipCoord p)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ heq
        have h' := congrArg vflipCoord heq; simpa [vflipCoord_invol] using h'
      · rintro ⟨⟨i, hi⟩, c⟩ hp
        refine ⟨vflipCoord (⟨i, hi⟩, c), ?_, vflipCoord_invol _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vflipCoord] at hp ⊢
        have hr : (⟨n - 1 - (n - 1 - i), by omega⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        simpa [hr] using hp
    rwa [hcard]
  · intro i hi1 hi2
    exact hint ⟨n - 1 - i.val, by omega⟩ (by simp; omega) (by simp; omega)
  · dsimp only; rw [he0, he1]; exact hbl
  · dsimp only; rw [he0, he1]; exact hbr
  · dsimp only; rw [he2, he3]; exact htl
  · dsimp only; rw [he2, he3]; exact htr

def sameColorGraph {n : ℕ} (f : Fin n × Fin 4 → Fin 4) : SimpleGraph (Fin n × Fin 4) where
  Adj p q := IsNbr p q ∧ f q = f p
  symm := ⟨fun _ _ h => ⟨isNbr_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun p h => isNbr_irrefl p h.1⟩

lemma even_card_deg_one_of_le_two {n : ℕ} (f : Fin n × Fin 4 → Fin 4)
    (hle : ∀ p : Fin n × Fin 4,
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2) :
    Even (Finset.univ.filter (fun p : Fin n × Fin 4 =>
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card := by
  classical
  let G := sameColorGraph f
  have hdeg : ∀ p, G.degree p = (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card := by
    intro p
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1; ext q
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hhand : ∑ p : Fin n × Fin 4, G.degree p = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsplit :
      ∑ p : Fin n × Fin 4, G.degree p =
      (Finset.univ.filter (fun p => G.degree p = 1)).card +
      2 * (Finset.univ.filter (fun p => G.degree p = 2)).card := by
    have hpt : ∀ p : Fin n × Fin 4,
        G.degree p = (if G.degree p = 1 then 1 else 0) + (if G.degree p = 2 then 2 else 0) := by
      intro p
      have hle_p : G.degree p ≤ 2 := by rw [hdeg]; exact hle p
      interval_cases h : G.degree p <;> simp
    calc ∑ p : Fin n × Fin 4, G.degree p
        = ∑ p : Fin n × Fin 4, ((if G.degree p = 1 then 1 else 0) + (if G.degree p = 2 then 2 else 0)) :=
          Finset.sum_congr rfl fun p _ => hpt p
      _ = (∑ p : Fin n × Fin 4, if G.degree p = 1 then 1 else 0) +
          (∑ p : Fin n × Fin 4, if G.degree p = 2 then 2 else 0) := Finset.sum_add_distrib
      _ = (Finset.univ.filter (fun p => G.degree p = 1)).card +
          2 * (Finset.univ.filter (fun p => G.degree p = 2)).card := by
          rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
  have heq1 :
      (Finset.univ.filter (fun p : Fin n × Fin 4 =>
        (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin 4 => G.degree p = 1)).card := by
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg]
  rw [heq1]
  refine ⟨G.edgeFinset.card - (Finset.univ.filter (fun p => G.degree p = 2)).card, ?_⟩
  omega

lemma not_both_sameColor_nbr {n : ℕ} (f : Fin n × Fin 4 → Fin 4)
    {p x y : Fin n × Fin 4}
    (hx : IsNbr p x ∧ f x = f p) (hy : IsNbr p y ∧ f y = f p)
    (hxy : IsNbr x y)
    (hdx : (Finset.univ.filter (fun q => IsNbr x q ∧ f q = f x)).card ≤ 1) : False := by
  have hsub : ({p, y} : Finset (Fin n × Fin 4)) ⊆
      Finset.univ.filter (fun q => IsNbr x q ∧ f q = f x) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hq with rfl | rfl
    · exact ⟨isNbr_symm hx.1, hx.2.symm⟩
    · exact ⟨hxy, hy.2.trans hx.2.symm⟩
  have hne : p ≠ y := fun h => isNbr_irrefl p (h ▸ hy.1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  omega

lemma top_left_corner_deg_le_one {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin 16)
    (hF : Forbidden hn M) (f : Fin n × Fin 4 → Fin 4) (hf : eqOneMap f = decodeMask M) :
    (Finset.univ.filter (fun q => IsNbr (⟨0, by omega⟩, (0 : Fin 4)) q ∧
      f q = f (⟨0, by omega⟩, (0 : Fin 4)))).card ≤ 1 := by
  let p : Fin n × Fin 4 := (⟨0, by omega⟩, 0)
  let Np := Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)
  change Np.card ≤ 1
  by_contra hgt
  have hge2 : 2 ≤ Np.card := by omega
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Np.card)
  simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  let c01 : Fin n × Fin 4 := (⟨0, by omega⟩, 1)
  let c10 : Fin n × Fin 4 := (⟨1, by omega⟩, 0)
  let c11 : Fin n × Fin 4 := (⟨1, by omega⟩, 1)
  have hcov : ∀ q : Fin n × Fin 4, IsNbr p q → q = c01 ∨ q = c10 ∨ q = c11 := by
    rintro ⟨⟨i, hi⟩, ⟨c, hc⟩⟩ hnb
    simp only [IsNbr, p, Fin.ext_iff, Fin.val_zero] at hnb
    have hi_le : i ≤ 1 := by omega
    have hc_le : c ≤ 1 := by omega
    interval_cases i <;> interval_cases c
    · omega
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hclique : ∀ u v : Fin n × Fin 4,
      (u = c01 ∨ u = c10 ∨ u = c11) → (v = c01 ∨ v = c10 ∨ v = c11) → u ≠ v → IsNbr u v := by
    intro u v hu hv hne
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | (unfold IsNbr; simp [c01, c10, c11])
  have hnbr_xy : IsNbr x y := hclique x y (hcov x hx.1) (hcov y hy.1) hxy_ne
  have hdeg_ge2 : ∀ u : Fin n × Fin 4, (Finset.univ.filter (fun q => IsNbr u q ∧ f q = f u)).card ≥ 2 →
      maskBit (M u.1) u.2 = false := by
    intro u hdu
    have hne1 : ¬ eqOneMap f u := by rw [eqOneMap_iff_filter_card]; omega
    rw [hf] at hne1
    simp only [decodeMask, Bool.not_eq_true] at hne1
    exact hne1
  have hpx_false : maskBit (M p.1) p.2 = false := hdeg_ge2 p hge2
  have hx_false : maskBit (M x.1) x.2 = false := by
    apply hdeg_ge2 x
    by_contra hlt
    exact not_both_sameColor_nbr f hx hy hnbr_xy (by omega)
  have hy_false : maskBit (M y.1) y.2 = false := by
    apply hdeg_ge2 y
    by_contra hlt
    exact not_both_sameColor_nbr f hy hx (isNbr_symm hnbr_xy) (by omega)
  have hc11_true : maskBit (M c11.1) c11.2 = true := (hF.2.1 ⟨1, by omega⟩ (by simp) (by simp; omega)).1
  have hx_ne11 : x ≠ c11 := fun h => by rw [h, hc11_true] at hx_false; simp at hx_false
  have hy_ne11 : y ≠ c11 := fun h => by rw [h, hc11_true] at hy_false; simp at hy_false
  have htl := hF.2.2.1
  rcases hcov x hx.1 with hxc | hxc | h11
  · rcases hcov y hy.1 with hyc | hyc | h11
    · exact hxy_ne (hxc.trans hyc.symm)
    · rw [hxc] at hx_false; rw [hyc] at hy_false
      simp only [p, c01, c10] at hpx_false hx_false hy_false
      simp [hpx_false, hx_false, hy_false] at htl
    · exact hy_ne11 h11
  · rcases hcov y hy.1 with hyc | hyc | h11
    · rw [hxc] at hx_false; rw [hyc] at hy_false
      simp only [p, c01, c10] at hpx_false hx_false hy_false
      simp [hpx_false, hx_false, hy_false] at htl
    · exact hxy_ne (hxc.trans hyc.symm)
    · exact hy_ne11 h11
  · exact hx_ne11 h11

lemma clique_neighborhood_deg_le_two {n : ℕ} (f : Fin n × Fin 4 → Fin 4)
    (p a1 a2 u b1 b2 : Fin n × Fin 4)
    (hcov : ∀ q : Fin n × Fin 4, IsNbr p q → q = a1 ∨ q = a2 ∨ q = u ∨ q = b1 ∨ q = b2)
    (hu_adj : IsNbr u a1 ∧ IsNbr u a2 ∧ IsNbr u b1 ∧ IsNbr u b2)
    (hu_deg : (Finset.univ.filter (fun q => IsNbr u q ∧ f q = f u)).card ≤ 1)
    (ha_adj : IsNbr a1 a2)
    (ha_deg : (Finset.univ.filter (fun q => IsNbr a1 q ∧ f q = f a1)).card ≤ 1)
    (hb_adj : IsNbr b1 b2)
    (hb_deg : (Finset.univ.filter (fun q => IsNbr b1 q ∧ f q = f b1)).card ≤ 1) :
    (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
  let Np := Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)
  change Np.card ≤ 2
  by_cases hu : u ∈ Np
  · have hsub : Np ⊆ {u} := by
      intro q hq
      simp only [Finset.mem_singleton]
      by_contra hqu
      simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at hu hq
      have hnb : IsNbr u q := by
        rcases hcov q hq.1 with rfl | rfl | rfl | rfl | rfl
        · exact hu_adj.1
        · exact hu_adj.2.1
        · exact absurd rfl hqu
        · exact hu_adj.2.2.1
        · exact hu_adj.2.2.2
      exact not_both_sameColor_nbr f hu hq hnb hu_deg
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  · let Sa : Finset (Fin n × Fin 4) := Np ∩ {a1, a2}
    let Sb : Finset (Fin n × Fin 4) := Np ∩ {b1, b2}
    have hsub : Np ⊆ Sa ∪ Sb := by
      intro q hq
      have hq' := hq
      simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      rcases hcov q hq'.1 with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
      · exact absurd hq hu
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
    have hSa : Sa.card ≤ 1 := by
      by_contra hgt
      have ha1 : a1 ∈ Np := by
        by_contra h1
        have : Sa ⊆ {a2} := by
          intro q hq; simp only [Sa, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq.2 with rfl | rfl
          · exact absurd hq.1 h1
          · rfl
        have := Finset.card_le_card this; simp at this; omega
      have ha2 : a2 ∈ Np := by
        by_contra h2
        have : Sa ⊆ {a1} := by
          intro q hq; simp only [Sa, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq.2 with rfl | rfl
          · rfl
          · exact absurd hq.1 h2
        have := Finset.card_le_card this; simp at this; omega
      simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      exact not_both_sameColor_nbr f ha1 ha2 ha_adj ha_deg
    have hSb : Sb.card ≤ 1 := by
      by_contra hgt
      have hb1 : b1 ∈ Np := by
        by_contra h1
        have : Sb ⊆ {b2} := by
          intro q hq; simp only [Sb, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq.2 with rfl | rfl
          · exact absurd hq.1 h1
          · rfl
        have := Finset.card_le_card this; simp at this; omega
      have hb2 : b2 ∈ Np := by
        by_contra h2
        have : Sb ⊆ {b1} := by
          intro q hq; simp only [Sb, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq.2 with rfl | rfl
          · rfl
          · exact absurd hq.1 h2
        have := Finset.card_le_card this; simp at this; omega
      simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      exact not_both_sameColor_nbr f hb1 hb2 hb_adj hb_deg
    calc Np.card ≤ (Sa ∪ Sb).card := Finset.card_le_card hsub
      _ ≤ Sa.card + Sb.card := Finset.card_union_le Sa Sb
      _ ≤ 2 := by omega

lemma deg_eq_hflip {n : ℕ} (f : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) :
    (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card =
    (Finset.univ.filter (fun q => IsNbr (hflipCoord p) q ∧
      f (hflipCoord q) = f (hflipCoord (hflipCoord p)))).card := by
  apply Finset.card_bij (fun q _ => hflipCoord q)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [hflipCoord_invol, hflipCoord_invol]
    exact ⟨isNbr_hflip.mpr hq.1, hq.2⟩
  · intro q1 _ q2 _ h
    have h' := congrArg hflipCoord h; simpa [hflipCoord_invol] using h'
  · intro q hq
    refine ⟨hflipCoord q, ?_, hflipCoord_invol q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [hflipCoord_invol] at hq
    exact ⟨isNbr_hflip.mp (by simpa [hflipCoord_invol] using hq.1), hq.2⟩

lemma deg_eq_vflip {n : ℕ} (f : Fin n × Fin 4 → Fin 4) (p : Fin n × Fin 4) :
    (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card =
    (Finset.univ.filter (fun q => IsNbr (vflipCoord p) q ∧
      f (vflipCoord q) = f (vflipCoord (vflipCoord p)))).card := by
  apply Finset.card_bij (fun q _ => vflipCoord q)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [vflipCoord_invol, vflipCoord_invol]
    exact ⟨isNbr_vflip.mpr hq.1, hq.2⟩
  · intro q1 _ q2 _ h
    have h' := congrArg vflipCoord h; simpa [vflipCoord_invol] using h'
  · intro q hq
    refine ⟨vflipCoord q, ?_, vflipCoord_invol q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [vflipCoord_invol] at hq
    exact ⟨isNbr_vflip.mp (by simpa [vflipCoord_invol] using hq.1), hq.2⟩

lemma all_corners_deg_le_one {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin 16)
    (hF : Forbidden hn M) (f : Fin n × Fin 4 → Fin 4) (hf : eqOneMap f = decodeMask M) :
    (Finset.univ.filter (fun q => IsNbr (⟨0, by omega⟩, (0 : Fin 4)) q ∧
      f q = f (⟨0, by omega⟩, (0 : Fin 4)))).card ≤ 1 ∧
    (Finset.univ.filter (fun q => IsNbr (⟨0, by omega⟩, (3 : Fin 4)) q ∧
      f q = f (⟨0, by omega⟩, (3 : Fin 4)))).card ≤ 1 ∧
    (Finset.univ.filter (fun q => IsNbr (⟨n - 1, by omega⟩, (0 : Fin 4)) q ∧
      f q = f (⟨n - 1, by omega⟩, (0 : Fin 4)))).card ≤ 1 ∧
    (Finset.univ.filter (fun q => IsNbr (⟨n - 1, by omega⟩, (3 : Fin 4)) q ∧
      f q = f (⟨n - 1, by omega⟩, (3 : Fin 4)))).card ≤ 1 := by
  have h1 := top_left_corner_deg_le_one hn M hF f hf
  have hfh : eqOneMap (fun q => f (hflipCoord q)) = decodeMask (fun i => revMask (M i)) := by
    funext p; rw [eq_iff_iff, eqOneMap_hflip, hf]; simp [decodeMask, hflipCoord, maskBit_revMask]
  have hfv : eqOneMap (fun q => f (vflipCoord q)) = decodeMask (fun i => M ⟨n - 1 - i.val, by omega⟩) := by
    funext p; rw [eq_iff_iff, eqOneMap_vflip, hf]; rfl
  have hfhv : eqOneMap (fun q => f (hflipCoord (vflipCoord q))) =
      decodeMask (fun i => revMask (M ⟨n - 1 - i.val, by omega⟩)) := by
    funext p
    have hv1 := eqOneMap_vflip (fun q => f (hflipCoord q)) p
    rw [eq_iff_iff, hv1, hfh]; rfl
  have h2_raw := top_left_corner_deg_le_one hn _ hF.hflip _ hfh
  have h3_raw := top_left_corner_deg_le_one hn _ hF.vflip _ hfv
  have h4_raw := top_left_corner_deg_le_one hn _ hF.vflip.hflip _ hfhv
  have hv_bot3 : vflipCoord ((⟨n - 1, by omega⟩, (3 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 3) :=
    Prod.ext (Fin.ext (by simp [vflipCoord])) rfl
  have hv_bot0 : vflipCoord ((⟨n - 1, by omega⟩, (0 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 0) :=
    Prod.ext (Fin.ext (by simp [vflipCoord])) rfl
  have hh_03 : hflipCoord ((⟨0, by omega⟩, (3 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 0) :=
    Prod.ext rfl (Fin.ext (by simp [hflipCoord]))
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [deg_eq_hflip f ((⟨0, by omega⟩, (3 : Fin 4)) : Fin n × Fin 4), hh_03]
    exact h2_raw
  · rw [deg_eq_vflip f ((⟨n - 1, by omega⟩, (0 : Fin 4)) : Fin n × Fin 4), hv_bot0]
    exact h3_raw
  · rw [deg_eq_vflip f ((⟨n - 1, by omega⟩, (3 : Fin 4)) : Fin n × Fin 4), hv_bot3,
      deg_eq_hflip (fun q => f (vflipCoord q)) ((⟨0, by omega⟩, (3 : Fin 4)) : Fin n × Fin 4), hh_03]
    have hcomm : ∀ q : Fin n × Fin 4, vflipCoord (hflipCoord q) = hflipCoord (vflipCoord q) := fun _ => rfl
    simpa [hcomm] using h4_raw

lemma isNbr_of_diff {n : ℕ} {p q : Fin n × Fin 4}
    (h1 : p.1.val = q.1.val ∨ p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)
    (h2 : p.2.val = q.2.val ∨ p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
    (hne : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val) : IsNbr p q := by
  unfold IsNbr
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · omega
    · exact Or.inl ⟨Fin.ext h1, h2⟩
  · rcases h2 with h2 | h2
    · exact Or.inr (Or.inl ⟨Fin.ext h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

lemma deg_le_two_of_forbidden_left {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin 16)
    (hF : Forbidden hn M) (f : Fin n × Fin 4 → Fin 4) (hf : eqOneMap f = decodeMask M) :
    (Finset.univ.filter (fun q => IsNbr (⟨0, by omega⟩, (1 : Fin 4)) q ∧
      f q = f (⟨0, by omega⟩, (1 : Fin 4)))).card ≤ 2 ∧
    (∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n →
      (Finset.univ.filter (fun q => IsNbr (i, (0 : Fin 4)) q ∧
        f q = f (i, (0 : Fin 4)))).card ≤ 2) := by
  have hcor := all_corners_deg_le_one hn M hF f hf
  have hint_deg : ∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n →
      ∀ c : Fin 4, c = 1 ∨ c = 2 →
      (Finset.univ.filter (fun q => IsNbr (i, c) q ∧ f q = f (i, c))).card ≤ 1 := by
    intro i hi1 hi2 c hc
    have h1 : eqOneMap f (i, c) := by
      rw [hf]
      rcases hc with rfl | rfl
      · exact (hF.2.1 i hi1 hi2).1
      · exact (hF.2.1 i hi1 hi2).2
    rw [eqOneMap_iff_filter_card] at h1
    omega
  constructor
  · apply clique_neighborhood_deg_le_two f
      (⟨0, by omega⟩, 1) (⟨0, by omega⟩, 0) (⟨1, by omega⟩, 0)
      (⟨1, by omega⟩, 1) (⟨1, by omega⟩, 2) (⟨0, by omega⟩, 2)
    · rintro ⟨⟨j, hj⟩, ⟨c, hc⟩⟩ hnb
      simp only [IsNbr, Fin.ext_iff, Fin.val_one] at hnb
      have hj_le : j ≤ 1 := by omega
      have hc_le : c ≤ 2 := by omega
      interval_cases j <;> interval_cases c
      · left; rfl
      · omega
      · right; right; right; right; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply isNbr_of_diff <;> simp)
    · exact hint_deg ⟨1, by omega⟩ (by simp) (by simp; omega) 1 (Or.inl rfl)
    · apply isNbr_of_diff <;> simp
    · exact hcor.1
    · apply isNbr_of_diff <;> simp
    · exact hint_deg ⟨1, by omega⟩ (by simp) (by simp; omega) 2 (Or.inr rfl)
  · intro i hi1 hi2
    have hil := i.isLt
    let a1 : Fin n × Fin 4 := if h : i.val = 1 then (⟨0, by omega⟩, 0) else (⟨i.val - 1, by omega⟩, 1)
    let a2 : Fin n × Fin 4 := if h : i.val = 1 then (⟨0, by omega⟩, 1) else (⟨i.val - 1, by omega⟩, 0)
    let u  : Fin n × Fin 4 := (i, 1)
    let b1 : Fin n × Fin 4 := if h : i.val + 2 = n then (⟨n - 1, by omega⟩, 0) else (⟨i.val + 1, by omega⟩, 1)
    let b2 : Fin n × Fin 4 := if h : i.val + 2 = n then (⟨n - 1, by omega⟩, 1) else (⟨i.val + 1, by omega⟩, 0)
    apply clique_neighborhood_deg_le_two f (i, 0) a1 a2 u b1 b2
    · rintro ⟨⟨j, hj⟩, ⟨c, hc⟩⟩ hnb
      simp only [IsNbr, Fin.ext_iff, Fin.val_zero] at hnb
      have hc_le : c ≤ 1 := by omega
      have hj_cases : j = i.val - 1 ∨ j = i.val ∨ j = i.val + 1 := by omega
      simp only [a1, a2, u, b1, b2]
      rcases hj_cases with rfl | rfl | rfl
      · by_cases ht : i.val = 1
        · simp only [ht, ↓reduceDIte]
          interval_cases c
          · left; exact Prod.ext (Fin.ext rfl) rfl
          · right; left; exact Prod.ext (Fin.ext rfl) rfl
        · simp only [ht, ↓reduceDIte]
          interval_cases c
          · right; left; exact Prod.ext (Fin.ext rfl) rfl
          · left; exact Prod.ext (Fin.ext rfl) rfl
      · interval_cases c
        · omega
        · right; right; left; exact Prod.ext (Fin.ext rfl) rfl
      · by_cases hb : i.val + 2 = n
        · simp only [hb, ↓reduceDIte]
          interval_cases c
          · right; right; right; left; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
          · right; right; right; right; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · simp only [hb, ↓reduceDIte]
          interval_cases c
          · right; right; right; right; exact Prod.ext (Fin.ext rfl) rfl
          · right; right; right; left; exact Prod.ext (Fin.ext rfl) rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [u, a1]; split_ifs <;> (apply isNbr_of_diff <;> simp <;> omega)
      · simp only [u, a2]; split_ifs <;> (apply isNbr_of_diff <;> simp <;> omega)
      · simp only [u, b1]; split_ifs <;> (apply isNbr_of_diff <;> simp <;> omega)
      · simp only [u, b2]; split_ifs <;> (apply isNbr_of_diff <;> simp <;> omega)
    · exact hint_deg i hi1 hi2 1 (Or.inl rfl)
    · simp only [a1, a2]; split_ifs <;> (apply isNbr_of_diff <;> simp)
    · simp only [a1]; split_ifs with h
      · exact hcor.1
      · exact hint_deg ⟨i.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) 1 (Or.inl rfl)
    · simp only [b1, b2]; split_ifs <;> (apply isNbr_of_diff <;> simp)
    · simp only [b1]; split_ifs with h
      · exact hcor.2.2.1
      · exact hint_deg ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) 1 (Or.inl rfl)

lemma not_realizable_of_forbidden {n : ℕ} (hn : 3 ≤ n) (M : Fin n → Fin 16)
    (hF : Forbidden hn M) : ¬ Realizable M := by
  rintro ⟨f, hf⟩
  have hle : ∀ p : Fin n × Fin 4,
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
    have hcor := all_corners_deg_le_one hn M hF f hf
    have hL := deg_le_two_of_forbidden_left hn M hF f hf
    have hfh : eqOneMap (fun q => f (hflipCoord q)) = decodeMask (fun i => revMask (M i)) := by
      funext p; rw [eq_iff_iff, eqOneMap_hflip, hf]; simp [decodeMask, hflipCoord, maskBit_revMask]
    have hfv : eqOneMap (fun q => f (vflipCoord q)) = decodeMask (fun i => M ⟨n - 1 - i.val, by omega⟩) := by
      funext p; rw [eq_iff_iff, eqOneMap_vflip, hf]; rfl
    have hfhv : eqOneMap (fun q => f (hflipCoord (vflipCoord q))) =
        decodeMask (fun i => revMask (M ⟨n - 1 - i.val, by omega⟩)) := by
      funext p
      have hv1 := eqOneMap_vflip (fun q => f (hflipCoord q)) p
      rw [eq_iff_iff, hv1, hfh]; rfl
    have hR := deg_le_two_of_forbidden_left hn _ hF.hflip _ hfh
    have hB := deg_le_two_of_forbidden_left hn _ hF.vflip _ hfv
    have hBR := deg_le_two_of_forbidden_left hn _ hF.vflip.hflip _ hfhv
    rintro ⟨i, c⟩
    have hil := i.isLt
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      fin_cases c
      · exact le_trans hcor.1 (by omega)
      · exact hL.1
      · change (Finset.univ.filter (fun q => IsNbr ((⟨0, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4) q ∧
          f q = f (⟨0, by omega⟩, 2))).card ≤ 2
        rw [deg_eq_hflip f ((⟨0, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4)]
        have hh : hflipCoord ((⟨0, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 1) :=
          Prod.ext rfl (Fin.ext (by simp [hflipCoord]))
        rw [hh]; exact hR.1
      · exact le_trans hcor.2.1 (by omega)
    · by_cases hin : i.val + 1 = n
      · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi]
        fin_cases c
        · exact le_trans hcor.2.2.1 (by omega)
        · change (Finset.univ.filter (fun q => IsNbr ((⟨n - 1, by omega⟩, (1 : Fin 4)) : Fin n × Fin 4) q ∧
            f q = f (⟨n - 1, by omega⟩, 1))).card ≤ 2
          rw [deg_eq_vflip f ((⟨n - 1, by omega⟩, (1 : Fin 4)) : Fin n × Fin 4)]
          have hv : vflipCoord ((⟨n - 1, by omega⟩, (1 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 1) :=
            Prod.ext (Fin.ext (by simp [vflipCoord])) rfl
          rw [hv]; exact hB.1
        · change (Finset.univ.filter (fun q => IsNbr ((⟨n - 1, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4) q ∧
            f q = f (⟨n - 1, by omega⟩, 2))).card ≤ 2
          rw [deg_eq_vflip f ((⟨n - 1, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4)]
          have hv : vflipCoord ((⟨n - 1, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 2) :=
            Prod.ext (Fin.ext (by simp [vflipCoord])) rfl
          rw [hv, deg_eq_hflip (fun q => f (vflipCoord q)) ((⟨0, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4)]
          have hh : hflipCoord ((⟨0, by omega⟩, (2 : Fin 4)) : Fin n × Fin 4) = (⟨0, by omega⟩, 1) :=
            Prod.ext rfl (Fin.ext (by simp [hflipCoord]))
          have hcomm : ∀ q : Fin n × Fin 4, vflipCoord (hflipCoord q) = hflipCoord (vflipCoord q) := fun _ => rfl
          rw [hh]; simpa [hcomm] using hBR.1
        · exact le_trans hcor.2.2.2 (by omega)
      · have hi1 : 1 ≤ i.val := by omega
        have hi2 : i.val + 1 < n := by omega
        fin_cases c
        · exact hL.2 i hi1 hi2
        · change (Finset.univ.filter (fun q => IsNbr (i, (1 : Fin 4)) q ∧ f q = f (i, 1))).card ≤ 2
          have h1 : eqOneMap f (i, 1) := by rw [hf]; exact (hF.2.1 i hi1 hi2).1
          rw [eqOneMap_iff_filter_card] at h1; omega
        · change (Finset.univ.filter (fun q => IsNbr (i, (2 : Fin 4)) q ∧ f q = f (i, 2))).card ≤ 2
          have h2 : eqOneMap f (i, 2) := by rw [hf]; exact (hF.2.1 i hi1 hi2).2
          rw [eqOneMap_iff_filter_card] at h2; omega
        · change (Finset.univ.filter (fun q => IsNbr (i, (3 : Fin 4)) q ∧ f q = f (i, 3))).card ≤ 2
          rw [deg_eq_hflip f (i, (3 : Fin 4))]
          have hh : hflipCoord (i, (3 : Fin 4)) = (i, (0 : Fin 4)) :=
            Prod.ext rfl (Fin.ext (by simp [hflipCoord]))
          rw [hh]; exact hR.2 i hi1 hi2
  have heven := even_card_deg_one_of_le_two f hle
  have hcard :
      (Finset.univ.filter (fun p : Fin n × Fin 4 =>
        (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eqOneMap_iff_filter_card, hf]; rfl
  rw [hcard] at heven
  exact (Nat.not_even_iff_odd.mpr hF.1) heven


/-! ### Part 4B: Connecting DFA rejection to Forbidden for n ≥ 5 -/

lemma maskBit_eq_testBit (m : Fin 16) (c : Fin 4) : maskBit m c = m.val.testBit c.val := by
  fin_cases m <;> fin_cases c <;> decide

def rowPop (m : Fin 16) : ℕ :=
  (Finset.univ.filter (fun c : Fin 4 => maskBit m c = true)).card

def rowPopNat (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0)

lemma rowPop_eq_nat (m : Fin 16) : rowPop m = rowPopNat m.val := by
  unfold rowPop rowPopNat
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [maskBit_eq_testBit, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

def rowPar (m : Fin 16) : Bool := (rowPop m % 2) == 1

lemma minPar_step_raw :
    natAll (fun q => if q == 16 then true else
      natAll (fun m =>
        let q2 := minTransT.g 512 (q * 16 + m)
        if q2 == 16 then true else
          minParBits.testBit q2 == xor (minParBits.testBit q) ((rowPopNat m % 2) == 1)) 16) 39 = true := by
  decide +kernel

lemma minPar_step (q : Fin 39) (hq : q ≠ ⟨16, by omega⟩) (m : Fin 16)
    (hm : minTrans q m ≠ ⟨16, by omega⟩) :
    minPar (minTrans q m) = xor (minPar q) (rowPar m) := by
  have h1 := natAll_spec _ 39 minPar_step_raw q.val q.isLt
  have hne1 : (q.val == 16) = false := beq_false_of_ne (fun he => hq (Fin.ext he))
  simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := natAll_spec _ 16 h1 m.val m.isLt
  have hne2 : (minTransT.g 512 (q.val * 16 + m.val) == 16) = false :=
    beq_false_of_ne (fun he => hm (Fin.ext he))
  simp only [hne2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
  simpa [minPar, minTrans, rowPar, rowPop_eq_nat] using h2

lemma minPar_zero : minPar 0 = false := by decide +kernel

lemma minTrans_ne_zero_raw :
    natAll (fun q => natAll (fun m => minTransT.g 512 (q * 16 + m) != 0) 16) 39 = true := by
  decide +kernel

lemma minTrans_ne_zero (q : Fin 39) (m : Fin 16) : minTrans q m ≠ 0 := by
  have h := natAll_spec _ 16 (natAll_spec _ 39 minTrans_ne_zero_raw q.val q.isLt) m.val m.isLt
  intro he
  have hv : minTransT.g 512 (q.val * 16 + m.val) = 0 := congrArg Fin.val he
  simp [hv] at h

lemma minPar_of_rej_raw :
    natAll (fun q => if q == 0 || minAccBits.testBit q then true else minParBits.testBit q) 39 = true := by
  decide +kernel

lemma minPar_of_rej (q : Fin 39) (hq0 : q ≠ 0) (hacc : minAcc q = false) : minPar q = true := by
  have h := natAll_spec _ 39 minPar_of_rej_raw q.val q.isLt
  have h0 : (q.val == 0) = false := beq_false_of_ne (fun he => hq0 (Fin.ext he))
  have ha : minAccBits.testBit q.val = false := hacc
  simpa [h0, ha, minPar] using h

lemma total_pop_eq_sum {n : ℕ} (M : Fin n → Fin 16) :
    (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (M p.1) p.2 = true)).card =
    ∑ i : Fin n, rowPop (M i) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowPop, Finset.card_filter]

lemma dfaRunAux_par {n : ℕ} (M : Fin n → Fin 16) (hne : dfaRunAux n M ≠ ⟨16, by omega⟩) :
    minPar (dfaRunAux n M) = ((∑ i : Fin n, rowPop (M i)) % 2 == 1) := by
  induction n with
  | zero => simp [dfaRunAux, minPar_zero]
  | succ n ih =>
    simp only [dfaRunAux] at hne ⊢
    have hprev : dfaRunAux n (fun i => M i.castSucc) ≠ ⟨16, by omega⟩ := by
      intro h; rw [h, minTrans_sink] at hne; exact hne rfl
    rw [minPar_step _ hprev _ hne, ih _ hprev, Fin.sum_univ_castSucc]
    unfold rowPar
    have hxor : ∀ a b : ℕ, xor ((a % 2) == 1) ((b % 2) == 1) = (((a + b) % 2) == 1) := by
      intro a b
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [Nat.add_mod, ha, hb]
    exact hxor _ _

lemma dfa_reject_odd_pop {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin 16) (hrej : ¬ dfaAccepts M) :
    Odd (Finset.univ.filter (fun p : Fin n × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
  have hacc : minAcc (dfaRunAux n M) = false := by
    unfold dfaAccepts at hrej; cases h : minAcc (dfaRunAux n M) <;> simp_all
  have hne16 : dfaRunAux n M ≠ ⟨16, by omega⟩ := by
    intro h; rw [h, minAcc_sink] at hacc; exact Bool.noConfusion hacc
  have hne0 : dfaRunAux n M ≠ 0 := by
    cases n with
    | zero => omega
    | succ k => exact minTrans_ne_zero _ _
  have hpar : minPar (dfaRunAux n M) = true := minPar_of_rej _ hne0 hacc
  rw [dfaRunAux_par M hne16] at hpar
  rw [total_pop_eq_sum]
  rw [beq_iff_eq] at hpar
  exact Nat.odd_iff.mpr hpar

def inS12Nat (q : Nat) : Bool :=
  q == 15 || q == 18 || q == 19 || q == 21 || q == 22 || q == 24 ||
  q == 25 || q == 30 || q == 31 || q == 33 || q == 34 || q == 35

def inS8Nat (q : Nat) : Bool :=
  q == 15 || q == 18 || q == 19 || q == 21 ||
  q == 22 || q == 24 || q == 33 || q == 34

def b0OfNat (q : Nat) : Bool := q == 15 || q == 19 || q == 22 || q == 33
def b3OfNat (q : Nat) : Bool := q == 15 || q == 18 || q == 19 || q == 21

def inS12 (q : Fin 39) : Bool := inS12Nat q.val
def inS8 (q : Fin 39) : Bool := inS8Nat q.val
def b0Of (q : Fin 39) : Bool := b0OfNat q.val
def b3Of (q : Fin 39) : Bool := b3OfNat q.val

def dead1Bits : Nat := 0x30000
def dead2Bits : Nat := 0x713c030000
def dead3Bits : Nat := 0x713c930000

def dead1 (q : Fin 39) : Bool := dead1Bits.testBit q.val
def dead2 (q : Fin 39) : Bool := dead2Bits.testBit q.val
def dead3 (q : Fin 39) : Bool := dead3Bits.testBit q.val

lemma dead1_spec_raw :
    natAll (fun q => if dead1Bits.testBit q then natAll (fun a => minTransT.g 512 (q * 16 + a) == 16) 16 else true) 39 = true := by
  decide +kernel

lemma dead1_spec (q : Fin 39) (hq : dead1 q = true) (a : Fin 16) : minTrans q a = ⟨16, by omega⟩ := by
  have h := natAll_spec _ 39 dead1_spec_raw q.val q.isLt
  have hq' : dead1Bits.testBit q.val = true := hq
  simp only [hq', ↓reduceIte] at h
  exact Fin.ext (beq_iff_eq.mp (natAll_spec _ 16 h a.val a.isLt))

lemma dead2_spec_raw :
    natAll (fun q => if dead2Bits.testBit q then natAll (fun a => dead1Bits.testBit (minTransT.g 512 (q * 16 + a))) 16 else true) 39 = true := by
  decide +kernel

lemma dead2_spec (q : Fin 39) (hq : dead2 q = true) (a : Fin 16) : dead1 (minTrans q a) = true := by
  have h := natAll_spec _ 39 dead2_spec_raw q.val q.isLt
  have hq' : dead2Bits.testBit q.val = true := hq
  simp only [hq', ↓reduceIte] at h
  exact natAll_spec _ 16 h a.val a.isLt

lemma dead3_spec_raw :
    natAll (fun q => if dead3Bits.testBit q then natAll (fun a => dead2Bits.testBit (minTransT.g 512 (q * 16 + a))) 16 else true) 39 = true := by
  decide +kernel

lemma dead3_spec (q : Fin 39) (hq : dead3 q = true) (a : Fin 16) : dead2 (minTrans q a) = true := by
  have h := natAll_spec _ 39 dead3_spec_raw q.val q.isLt
  have hq' : dead3Bits.testBit q.val = true := hq
  simp only [hq', ↓reduceIte] at h
  exact natAll_spec _ 16 h a.val a.isLt

lemma dfa_pref2_raw :
    natAll (fun m0 => natAll (fun m1 =>
      let q2 := minTransT.g 512 (minTransT.g 512 m0 * 16 + m1)
      if inS12Nat q2 then
        m1.testBit 1 && m1.testBit 2 &&
        (m0.testBit 0 || m0.testBit 1 || m1.testBit 0) &&
        (m0.testBit 2 || m0.testBit 3 || m1.testBit 3)
      else dead3Bits.testBit q2) 16) 16 = true := by
  decide +kernel

lemma dfa_pref2_check (m0 m1 : Fin 16) :
    let q2 := minTrans (minTrans 0 m0) m1
    (inS12 q2 = true →
      maskBit m1 1 = true ∧ maskBit m1 2 = true ∧
      (maskBit m0 0 = true ∨ maskBit m0 1 = true ∨ maskBit m1 0 = true) ∧
      (maskBit m0 2 = true ∨ maskBit m0 3 = true ∨ maskBit m1 3 = true)) ∧
    (inS12 q2 = false → dead3 q2 = true) := by
  have h := natAll_spec _ 16 (natAll_spec _ 16 dfa_pref2_raw m0.val m0.isLt) m1.val m1.isLt
  have hq2 : (minTrans (minTrans 0 m0) m1).val = minTransT.g 512 (minTransT.g 512 m0.val * 16 + m1.val) := by
    simp [minTrans]
  constructor
  · intro hin
    have hin' : inS12Nat (minTransT.g 512 (minTransT.g 512 m0.val * 16 + m1.val)) = true := by
      simpa [inS12, hq2] using hin
    simp only [hin', ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [maskBit_eq_testBit, Fin.val_zero, Fin.val_one, Fin.val_two]
    change m1.val.testBit 1 = true ∧ m1.val.testBit 2 = true ∧
      (m0.val.testBit 0 = true ∨ m0.val.testBit 1 = true ∨ m1.val.testBit 0 = true) ∧
      (m0.val.testBit 2 = true ∨ m0.val.testBit 3 = true ∨ m1.val.testBit 3 = true)
    rcases h with ⟨⟨⟨h1, h2⟩, htl⟩, htr⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rcases htl with (ha | hb) | hc
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hc)
    · rcases htr with (ha | hb) | hc
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hc)
  · intro hout
    have hout' : inS12Nat (minTransT.g 512 (minTransT.g 512 m0.val * 16 + m1.val)) = false := by
      simpa [inS12, hq2] using hout
    simp only [hout', Bool.false_eq_true, ↓reduceIte] at h
    simpa [dead3, hq2] using h

lemma dfa_s12_step_raw :
    natAll (fun q => if inS12Nat q then
      natAll (fun m =>
        let q' := minTransT.g 512 (q * 16 + m)
        if m.testBit 1 && m.testBit 2 then
          inS8Nat q' && (b0OfNat q' == m.testBit 0) && (b3OfNat q' == m.testBit 3)
        else dead2Bits.testBit q') 16
      else true) 39 = true := by
  decide +kernel

lemma dfa_s12_step (q : Fin 39) (hq : inS12 q = true) (m : Fin 16) :
    ((maskBit m 1 = true ∧ maskBit m 2 = true) →
      inS8 (minTrans q m) = true ∧
      b0Of (minTrans q m) = maskBit m 0 ∧
      b3Of (minTrans q m) = maskBit m 3) ∧
    (¬ (maskBit m 1 = true ∧ maskBit m 2 = true) → dead2 (minTrans q m) = true) := by
  have h1 := natAll_spec _ 39 dfa_s12_step_raw q.val q.isLt
  have hq' : inS12Nat q.val = true := hq
  simp only [hq', ↓reduceIte] at h1
  have h := natAll_spec _ 16 h1 m.val m.isLt
  simp only [maskBit_eq_testBit, Fin.val_zero, Fin.val_one, Fin.val_two]
  change ((m.val.testBit 1 = true ∧ m.val.testBit 2 = true) →
      inS8 (minTrans q m) = true ∧ b0Of (minTrans q m) = m.val.testBit 0 ∧ b3Of (minTrans q m) = m.val.testBit 3) ∧
    (¬ (m.val.testBit 1 = true ∧ m.val.testBit 2 = true) → dead2 (minTrans q m) = true)
  constructor
  · rintro ⟨hm1, hm2⟩
    have hm12 : (m.val.testBit 1 && m.val.testBit 2) = true := by simp [hm1, hm2]
    simp only [hm12, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro hnot
    have hm12 : (m.val.testBit 1 && m.val.testBit 2) = false := by
      cases h1 : m.val.testBit 1 <;> cases h2 : m.val.testBit 2 <;> simp_all
    simp only [hm12, Bool.false_eq_true, ↓reduceIte] at h
    exact h

lemma dfa_s8_step_raw :
    natAll (fun q => if inS8Nat q then
      natAll (fun m =>
        let q' := minTransT.g 512 (q * 16 + m)
        if m.testBit 1 && m.testBit 2 then
          inS8Nat q' && (b0OfNat q' == m.testBit 0) && (b3OfNat q' == m.testBit 3)
        else dead1Bits.testBit q') 16
      else true) 39 = true := by
  decide +kernel

lemma dfa_s8_step (q : Fin 39) (hq : inS8 q = true) (m : Fin 16) :
    ((maskBit m 1 = true ∧ maskBit m 2 = true) →
      inS8 (minTrans q m) = true ∧
      b0Of (minTrans q m) = maskBit m 0 ∧
      b3Of (minTrans q m) = maskBit m 3) ∧
    (¬ (maskBit m 1 = true ∧ maskBit m 2 = true) → dead1 (minTrans q m) = true) := by
  have h1 := natAll_spec _ 39 dfa_s8_step_raw q.val q.isLt
  have hq' : inS8Nat q.val = true := hq
  simp only [hq', ↓reduceIte] at h1
  have h := natAll_spec _ 16 h1 m.val m.isLt
  simp only [maskBit_eq_testBit, Fin.val_zero, Fin.val_one, Fin.val_two]
  change ((m.val.testBit 1 = true ∧ m.val.testBit 2 = true) →
      inS8 (minTrans q m) = true ∧ b0Of (minTrans q m) = m.val.testBit 0 ∧ b3Of (minTrans q m) = m.val.testBit 3) ∧
    (¬ (m.val.testBit 1 = true ∧ m.val.testBit 2 = true) → dead1 (minTrans q m) = true)
  constructor
  · rintro ⟨hm1, hm2⟩
    have hm12 : (m.val.testBit 1 && m.val.testBit 2) = true := by simp [hm1, hm2]
    simp only [hm12, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro hnot
    have hm12 : (m.val.testBit 1 && m.val.testBit 2) = false := by
      cases h1 : m.val.testBit 1 <;> cases h2 : m.val.testBit 2 <;> simp_all
    simp only [hm12, Bool.false_eq_true, ↓reduceIte] at h
    exact h

lemma dfa_s8_last_raw :
    natAll (fun q => if inS8Nat q then
      natAll (fun m =>
        if minAccBits.testBit (minTransT.g 512 (q * 16 + m)) then true else
          (m.testBit 0 || m.testBit 1 || b0OfNat q) &&
          (m.testBit 2 || m.testBit 3 || b3OfNat q)) 16
      else true) 39 = true := by
  decide +kernel

lemma dfa_s8_last (q : Fin 39) (hq : inS8 q = true) (m : Fin 16)
    (hacc : minAcc (minTrans q m) = false) :
    (maskBit m 0 = true ∨ maskBit m 1 = true ∨ b0Of q = true) ∧
    (maskBit m 2 = true ∨ maskBit m 3 = true ∨ b3Of q = true) := by
  have h1 := natAll_spec _ 39 dfa_s8_last_raw q.val q.isLt
  have hq' : inS8Nat q.val = true := hq
  simp only [hq', ↓reduceIte] at h1
  have h := natAll_spec _ 16 h1 m.val m.isLt
  have ha : minAccBits.testBit (minTransT.g 512 (q.val * 16 + m.val)) = false := hacc
  simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [maskBit_eq_testBit, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (m.val.testBit 0 = true ∨ m.val.testBit 1 = true ∨ b0Of q = true) ∧
    (m.val.testBit 2 = true ∨ m.val.testBit 3 = true ∨ b3Of q = true)
  rcases h with ⟨hbl, hbr⟩
  constructor
  · rcases hbl with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · rcases hbr with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)

def dfaRunFrom (q : Fin 39) : (k : ℕ) → (Fin k → Fin 16) → Fin 39
  | 0, _ => q
  | k + 1, M => minTrans (dfaRunFrom q k (fun i => M i.castSucc)) (M (Fin.last k))

lemma dfaRunAux_prefix {n : ℕ} (M : Fin n → Fin 16) (k : ℕ) (hk : k ≤ n) :
    dfaRunAux n M =
      dfaRunFrom (dfaRunAux k (fun i : Fin k => M ⟨i.val, by omega⟩)) (n - k)
        (fun i : Fin (n - k) => M ⟨k + i.val, by omega⟩) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn
      have hsub0 : n + 1 - (n + 1) = 0 := Nat.sub_self _
      change dfaRunAux (n + 1) M =
        dfaRunFrom (dfaRunAux (n + 1) (fun i => M ⟨i.val, i.isLt⟩)) (n + 1 - (n + 1)) _
      generalize hq : dfaRunAux (n + 1) (fun i => M ⟨i.val, i.isLt⟩) = q
      have hM : (fun i : Fin (n + 1) => M ⟨i.val, i.isLt⟩) = M := rfl
      rw [hM] at hq
      rw [← hq]
      generalize_proofs pf
      revert pf
      rw [hsub0]
      intro _; rfl
    · have hk' : k ≤ n := by omega
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      have heq :
          dfaRunFrom (dfaRunAux k (fun i : Fin k => M ⟨i.val, by omega⟩)) (n + 1 - k)
            (fun i : Fin (n + 1 - k) => M ⟨k + i.val, by omega⟩) =
          minTrans (dfaRunFrom (dfaRunAux k (fun i : Fin k => M ⟨i.val, by omega⟩)) (n - k)
            (fun i : Fin (n - k) => M ⟨k + i.val, by omega⟩)) (M (Fin.last n)) := by
        generalize hq : dfaRunAux k (fun i : Fin k => M ⟨i.val, by omega⟩) = q
        have h1 : ∀ (m : ℕ) (hm : m = (n - k) + 1) (f : Fin m → Fin 16),
            dfaRunFrom q m f = minTrans (dfaRunFrom q (n - k) (fun i => f ⟨i.val, by omega⟩))
              (f ⟨n - k, by omega⟩) := by
          intro m hm f; subst hm; rfl
        rw [h1 (n + 1 - k) hsub]
        congr 1
        congr 1; ext; dsimp; omega
      rw [heq, dfaRunAux, ih (fun i => M i.castSucc) hk']
      rfl

lemma dfaRunFrom_eq_sink_of_prefix {k : ℕ} {q : Fin 39} {M : Fin k → Fin 16}
    {j : ℕ} (hj : j ≤ k)
    (hsink : dfaRunFrom q j (fun i => M ⟨i.val, by omega⟩) = ⟨16, by omega⟩) :
    dfaRunFrom q k M = ⟨16, by omega⟩ := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; exact hsink
  | succ k ih =>
    by_cases hjk : j = k + 1
    · subst hjk; exact hsink
    · have hj' : j ≤ k := by omega
      simp only [dfaRunFrom]
      rw [ih hj' hsink, minTrans_sink]

lemma dfa_reject_imp_forbidden_ge_5 {n : ℕ} (hn : 4 < n) (M : Fin n → Fin 16)
    (hrej : ¬ dfaAccepts M) : Forbidden (by omega : 3 ≤ n) M := by
  have hacc : minAcc (dfaRunAux n M) = false := by
    unfold dfaAccepts at hrej; cases h : minAcc (dfaRunAux n M) <;> simp_all
  have hne16 : dfaRunAux n M ≠ ⟨16, by omega⟩ := by
    intro h; rw [h, minAcc_sink] at hacc; exact Bool.noConfusion hacc
  have hodd := dfa_reject_odd_pop (by omega) M hrej
  let Q (k : ℕ) (hk : k ≤ n) : Fin 39 := dfaRunAux k (fun i : Fin k => M ⟨i.val, by omega⟩)
  have hQ_step : ∀ k (hk : k + 1 ≤ n),
      Q (k + 1) hk = minTrans (Q k (by omega)) (M ⟨k, by omega⟩) := fun _ _ => rfl
  have hQ2 : Q 2 (by omega) = minTrans (minTrans 0 (M ⟨0, by omega⟩)) (M ⟨1, by omega⟩) := rfl
  have hS12_2 : inS12 (Q 2 (by omega)) = true := by
    by_contra hnot
    have hf : inS12 (Q 2 (by omega)) = false := by cases h : inS12 (Q 2 (by omega)) <;> simp_all
    have hd3 := (dfa_pref2_check (M ⟨0, by omega⟩) (M ⟨1, by omega⟩)).2 (by simpa [hQ2] using hf)
    have h3 : minTrans (minTrans (minTrans (Q 2 (by omega)) (M ⟨2, by omega⟩)) (M ⟨3, by omega⟩))
        (M ⟨4, by omega⟩) = ⟨16, by omega⟩ :=
      dead1_spec _ (dead2_spec _ (dead3_spec _ (by simpa [hQ2] using hd3) _) _) _
    have hrun := dfaRunAux_prefix M 2 (by omega)
    have hs3 : dfaRunFrom (Q 2 (by omega)) 3
        (fun i : Fin 3 => M ⟨2 + i.val, by omega⟩) = ⟨16, by omega⟩ := by
      simpa [dfaRunFrom] using h3
    have hfull := dfaRunFrom_eq_sink_of_prefix
      (M := fun i : Fin (n - 2) => M ⟨2 + i.val, by omega⟩) (j := 3) (by omega) hs3
    rw [← hrun] at hfull
    exact hne16 hfull
  have hpref := (dfa_pref2_check (M ⟨0, by omega⟩) (M ⟨1, by omega⟩)).1 (by simpa [hQ2] using hS12_2)
  have hmid2 : maskBit (M ⟨2, by omega⟩) 1 = true ∧ maskBit (M ⟨2, by omega⟩) 2 = true := by
    by_contra hnot
    have hd2 := (dfa_s12_step (Q 2 (by omega)) hS12_2 (M ⟨2, by omega⟩)).2 hnot
    have h2 : minTrans (minTrans (Q 3 (by omega)) (M ⟨3, by omega⟩)) (M ⟨4, by omega⟩) = ⟨16, by omega⟩ :=
      dead1_spec _ (dead2_spec _ (by simpa [hQ_step 2 (by omega)] using hd2) _) _
    have hrun := dfaRunAux_prefix M 3 (by omega)
    have hs2 : dfaRunFrom (Q 3 (by omega)) 2
        (fun i : Fin 2 => M ⟨3 + i.val, by omega⟩) = ⟨16, by omega⟩ := by
      simpa [dfaRunFrom] using h2
    have hfull := dfaRunFrom_eq_sink_of_prefix
      (M := fun i : Fin (n - 3) => M ⟨3 + i.val, by omega⟩) (j := 2) (by omega) hs2
    rw [← hrun] at hfull
    exact hne16 hfull
  have hloop : ∀ k, (hk1 : 3 ≤ k) → (hk2 : k ≤ n - 1) →
      inS8 (Q k (by omega)) = true ∧
      b0Of (Q k (by omega)) = maskBit (M ⟨k - 1, by omega⟩) 0 ∧
      b3Of (Q k (by omega)) = maskBit (M ⟨k - 1, by omega⟩) 3 ∧
      maskBit (M ⟨k - 1, by omega⟩) 1 = true ∧
      maskBit (M ⟨k - 1, by omega⟩) 2 = true := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk3 : k = 2
      · subst hk3
        have hstep := (dfa_s12_step (Q 2 (by omega)) hS12_2 (M ⟨2, by omega⟩)).1 hmid2
        rw [hQ_step 2 (by omega)]
        exact ⟨hstep.1, hstep.2.1, hstep.2.2, hmid2.1, hmid2.2⟩
      · have ih' := ih (by omega) (by omega)
        have hmidk : maskBit (M ⟨k, by omega⟩) 1 = true ∧ maskBit (M ⟨k, by omega⟩) 2 = true := by
          by_contra hnot
          have hd1 := (dfa_s8_step (Q k (by omega)) ih'.1 (M ⟨k, by omega⟩)).2 hnot
          have h1 : minTrans (Q (k + 1) (by omega)) (M ⟨k + 1, by omega⟩) = ⟨16, by omega⟩ :=
            dead1_spec _ (by simpa [hQ_step k (by omega)] using hd1) _
          have hrun := dfaRunAux_prefix M (k + 1) (by omega)
          have hs1 : dfaRunFrom (Q (k + 1) (by omega)) 1
              (fun i : Fin 1 => M ⟨(k + 1) + i.val, by omega⟩) = ⟨16, by omega⟩ := by
            simpa [dfaRunFrom] using h1
          have hfull := dfaRunFrom_eq_sink_of_prefix
            (M := fun i : Fin (n - (k + 1)) => M ⟨(k + 1) + i.val, by omega⟩) (j := 1) (by omega) hs1
          rw [← hrun] at hfull
          exact hne16 hfull
        have hstep := (dfa_s8_step (Q k (by omega)) ih'.1 (M ⟨k, by omega⟩)).1 hmidk
        rw [hQ_step k (by omega)]
        exact ⟨hstep.1, hstep.2.1, hstep.2.2, hmidk.1, hmidk.2⟩
  have hlast_prev := hloop (n - 1) (by omega) (by omega)
  have hQn : dfaRunAux n M = minTrans (Q (n - 1) (by omega)) (M ⟨n - 1, by omega⟩) := by
    have hrun := dfaRunAux_prefix M (n - 1) (by omega)
    have h1 : n - (n - 1) = 1 := by omega
    rw [hrun]
    change dfaRunFrom (Q (n - 1) (by omega)) (n - (n - 1)) _ = minTrans (Q (n - 1) (by omega)) _
    generalize hq : Q (n - 1) (by omega) = q
    have hstep1 : ∀ (m : ℕ) (hm : m = 1) (f : Fin m → Fin 16),
        dfaRunFrom q m f = minTrans q (f ⟨0, by omega⟩) := by
      intro m hm f; subst hm; rfl
    rw [hstep1 (n - (n - 1)) h1]
    congr 1
  rw [hQn] at hacc
  have hbot := dfa_s8_last (Q (n - 1) (by omega)) hlast_prev.1 (M ⟨n - 1, by omega⟩) hacc
  rw [hlast_prev.2.1, hlast_prev.2.2.1] at hbot
  refine ⟨hodd, ?_, hpref.2.2.1, hpref.2.2.2, ?_, ?_⟩
  · intro i hi1 hi2
    by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; exact ⟨hpref.1, hpref.2.1⟩
    · have hl := hloop (i.val + 1) (by omega) (by omega)
      have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      simpa [heq] using ⟨hl.2.2.2.1, hl.2.2.2.2⟩
  · have hsub : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
    simpa [hsub] using hbot.1
  · have hsub : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
    simpa [hsub] using hbot.2


/-! ### Part 4C: Upper Bound for n = 1, 2, 3, 4 (100% Pure Graph Theory for n = 1, 3, 4) -/

lemma upper_bound_n1 (M : Fin 1 → Fin 16) (hR : Realizable M) : dfaAccepts M := by
  by_contra hrej
  have hodd := dfa_reject_odd_pop (by omega) M hrej
  rcases hR with ⟨f, hf⟩
  have hle : ∀ p : Fin 1 × Fin 4,
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
    rintro ⟨⟨i, hi⟩, ⟨c, hc⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0
    have hsub :
        Finset.univ.filter (fun q : Fin 1 × Fin 4 => IsNbr (⟨0, hi⟩, ⟨c, hc⟩) q ∧ f q = f (⟨0, hi⟩, ⟨c, hc⟩)) ⊆
        Finset.univ.filter (fun q : Fin 1 × Fin 4 => q.2.val + 1 = c ∨ c + 1 = q.2.val) := by
      rintro ⟨⟨qi, hqi⟩, ⟨qc, hqc⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hnb := hq.1
      unfold IsNbr at hnb
      simp only [Fin.ext_iff] at hnb
      omega
    have hcard := Finset.card_le_card hsub
    have hle2 : ∀ c : Fin 4,
        (Finset.univ.filter (fun q : Fin 1 × Fin 4 => q.2.val + 1 = c.val ∨ c.val + 1 = q.2.val)).card ≤ 2 := by
      decide
    exact le_trans hcard (hle2 ⟨c, hc⟩)
  have heven := even_card_deg_one_of_le_two f hle
  have hcard :
      (Finset.univ.filter (fun p : Fin 1 × Fin 4 =>
        (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card =
      (Finset.univ.filter (fun p : Fin 1 × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eqOneMap_iff_filter_card, hf]; rfl
  rw [hcard] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven


def maskFromCounts (c0 c1 c2 c3 : Nat) : Fin 16 :=
  ⟨(if c0 == 1 then 1 else 0) + (if c1 == 1 then 2 else 0) +
   (if c2 == 1 then 4 else 0) + (if c3 == 1 then 8 else 0),
   by split_ifs <;> omega⟩

lemma maskBit_maskFromCounts (c0 c1 c2 c3 : Nat) (c : Fin 4) :
    maskBit (maskFromCounts c0 c1 c2 c3) c = true ↔
      (match c.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) = 1 := by
  fin_cases c <;> simp only [maskBit, maskFromCounts] <;> split_ifs <;> simp_all

def n2RowMasksNat (r0 r1 : Nat) : Nat × Nat :=
  let a0 := r0 &&& 3; let a1 := (r0 >>> 2) &&& 3; let a2 := (r0 >>> 4) &&& 3; let a3 := (r0 >>> 6) &&& 3
  let b0 := r1 &&& 3; let b1 := (r1 >>> 2) &&& 3; let b2 := (r1 >>> 4) &&& 3; let b3 := (r1 >>> 6) &&& 3
  let s01 := if a0 == a1 then 1 else 0; let s12 := if a1 == a2 then 1 else 0; let s23 := if a2 == a3 then 1 else 0
  let t01 := if b0 == b1 then 1 else 0; let t12 := if b1 == b2 then 1 else 0; let t23 := if b2 == b3 then 1 else 0
  let x00 := if a0 == b0 then 1 else 0; let x01 := if a0 == b1 then 1 else 0
  let x10 := if a1 == b0 then 1 else 0; let x11 := if a1 == b1 then 1 else 0; let x12 := if a1 == b2 then 1 else 0
  let x21 := if a2 == b1 then 1 else 0; let x22 := if a2 == b2 then 1 else 0; let x23 := if a2 == b3 then 1 else 0
  let x32 := if a3 == b2 then 1 else 0; let x33 := if a3 == b3 then 1 else 0
  let m0 :=
    (if s01 + x00 + x01 == 1 then 1 else 0) +
    (if s01 + s12 + x10 + x11 + x12 == 1 then 2 else 0) +
    (if s12 + s23 + x21 + x22 + x23 == 1 then 4 else 0) +
    (if s23 + x32 + x33 == 1 then 8 else 0)
  let m1 :=
    (if x00 + x10 + t01 == 1 then 1 else 0) +
    (if x01 + x11 + x21 + t01 + t12 == 1 then 2 else 0) +
    (if x12 + x22 + x32 + t12 + t23 == 1 then 4 else 0) +
    (if x23 + x33 + t23 == 1 then 8 else 0)
  (m0, m1)

def n2PairOk (cr0 r1 : Nat) : Bool :=
  let (m0, m1) := n2RowMasksNat (canonRowsT.g 8 cr0) r1
  minAccBits.testBit (minTransT.g 512 (minTransT.g 512 m0 * 16 + m1))

lemma n2PairOk_0 : natAll (fun cr0 => natAll (n2PairOk cr0) 256) 5 = true := by decide +kernel
lemma n2PairOk_1 : natAll (fun k => natAll (n2PairOk (5 + k)) 256) 5 = true := by decide +kernel
lemma n2PairOk_2 : natAll (fun k => natAll (n2PairOk (10 + k)) 256) 5 = true := by decide +kernel

lemma n2PairOk_all (cr0 : Fin 15) (r1 : Fin 256) : n2PairOk cr0.val r1.val = true := by
  by_cases h1 : cr0.val < 5
  · exact natAll_spec _ 256 (natAll_spec _ 5 n2PairOk_0 cr0.val h1) r1.val r1.isLt
  · by_cases h2 : cr0.val < 10
    · have h := natAll_spec _ 256 (natAll_spec _ 5 n2PairOk_1 (cr0.val - 5) (by omega)) r1.val r1.isLt
      rwa [show 5 + (cr0.val - 5) = cr0.val by omega] at h
    · have h := natAll_spec _ 256 (natAll_spec _ 5 n2PairOk_2 (cr0.val - 10) (by omega)) r1.val r1.isLt
      rwa [show 10 + (cr0.val - 10) = cr0.val by omega] at h

def n2RowMasks (cr0 : Fin 15) (r1 : Fin 256) : Fin 16 × Fin 16 :=
  let r0 := canonRowsT.g 8 cr0.val
  let m0 := maskFromCounts
    (degSameNat r0 0 + degCrossNat r0 r1.val 0)
    (degSameNat r0 1 + degCrossNat r0 r1.val 1)
    (degSameNat r0 2 + degCrossNat r0 r1.val 2)
    (degSameNat r0 3 + degCrossNat r0 r1.val 3)
  let m1 := maskFromCounts
    (degCrossNat r1.val r0 0 + degSameNat r1.val 0)
    (degCrossNat r1.val r0 1 + degSameNat r1.val 1)
    (degCrossNat r1.val r0 2 + degSameNat r1.val 2)
    (degCrossNat r1.val r0 3 + degSameNat r1.val 3)
  (m0, m1)

lemma n2RowMasks_val_eq (r0 r1 : Nat) :
    (maskFromCounts
      (degSameNat r0 0 + degCrossNat r0 r1 0)
      (degSameNat r0 1 + degCrossNat r0 r1 1)
      (degSameNat r0 2 + degCrossNat r0 r1 2)
      (degSameNat r0 3 + degCrossNat r0 r1 3)).val = (n2RowMasksNat r0 r1).1 ∧
    (maskFromCounts
      (degCrossNat r1 r0 0 + degSameNat r1 0)
      (degCrossNat r1 r0 1 + degSameNat r1 1)
      (degCrossNat r1 r0 2 + degSameNat r1 2)
      (degCrossNat r1 r0 3 + degSameNat r1 3)).val = (n2RowMasksNat r0 r1).2 := by
  have hc : ∀ x y : Nat, (x == y) = (y == x) := fun x y => by
    by_cases h : x = y <;> simp [h, eq_comm]
  simp only [maskFromCounts, n2RowMasksNat, degSameNat, degCrossNat]
  constructor
  · congr 1
    · congr 1
      · congr 1
        · simp only [add_assoc]
        · congr 1; simp only [hc, add_assoc]
      · congr 1; simp only [hc, add_assoc]
    · congr 1; simp only [hc, add_assoc]
  · congr 1
    · congr 1
      · congr 1
        · congr 1; simp only [hc, add_assoc]
        · congr 1; simp only [hc, add_assoc]
      · congr 1; simp only [hc, add_assoc]
    · congr 1; simp only [hc, add_assoc]

lemma n2_all_canon_acc (cr0 : Fin 15) (r1 : Fin 256) :
    let (m0, m1) := n2RowMasks cr0 r1
    minAcc (minTrans (minTrans 0 m0) m1) = true := by
  have h := n2PairOk_all cr0 r1
  have hv := n2RowMasks_val_eq (canonRowsT.g 8 cr0.val) r1.val
  change minAccBits.testBit (minTransT.g 512 (minTransT.g 512 (0 * 16 + (n2RowMasks cr0 r1).1.val) * 16 + (n2RowMasks cr0 r1).2.val)) = true
  simp only [zero_mul, zero_add]
  have hv1 : (n2RowMasks cr0 r1).1.val = (n2RowMasksNat (canonRowsT.g 8 cr0.val) r1.val).1 := hv.1
  have hv2 : (n2RowMasks cr0 r1).2.val = (n2RowMasksNat (canonRowsT.g 8 cr0.val) r1.val).2 := hv.2
  rw [hv1, hv2]
  exact h

lemma upper_bound_n2 (M : Fin 2 → Fin 16) (hR : Realizable M) : dfaAccepts M := by
  rcases hR with ⟨f, hf⟩
  let r0 : Fin 256 := encodeRowColors (fun c => f (0, c))
  have hspec := canonPerm_spec r0
  let p : Fin 256 := ⟨canonPermT.g 128 r0.val, canonPermT_lt r0⟩
  let cr0 : Fin 15 := ⟨r2InfoT.g 128 r0.val &&& 15, hspec.1⟩
  have hinj : Function.Injective (permFn p) := hspec.2.1
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective (permFn p) (Finite.injective_iff_bijective.mp hinj)
  let f' : Fin 2 × Fin 4 → Fin 4 := fun q => π (f q)
  have hf' : eqOneMap f' = decodeMask M := by
    rw [← hf]; exact eqOneMap_comp_perm π f
  let r0' : Fin 256 := canonRowFin cr0
  let r1' : Fin 256 := encodeRowColors (fun c => f' (1, c))
  let rows : Fin 2 → Fin 256 := fun i => if i = 0 then r0' else r1'
  have hrows_eq : ∀ q : Fin 2 × Fin 4, f' q = rowCol (rows q.1) q.2 := by
    rintro ⟨i, c⟩
    fin_cases i
    · change f' (0, c) = rowCol r0' c
      apply Fin.ext
      have hc0 := hspec.2.2.1 c
      have hrc : rowCol r0 c = f (0, c) := rowCol_encodeRowColors (fun c => f (0, c)) c
      change (permFn p (f (0, c))).val = ((canonRowsT.g 8 cr0.val) >>> (2 * c.val)) &&& 3
      rw [← hrc]
      exact hc0
    · change f' (1, c) = rowCol r1' c
      exact (rowCol_encodeRowColors (fun c => f' (1, c)) c).symm
  have hcheck : ∀ x y : Fin 16, (∀ c : Fin 4, maskBit x c = maskBit y c) → x = y := by decide
  have hM0 : M 0 = (n2RowMasks cr0 r1').1 := by
    apply hcheck; intro c; rw [Bool.eq_iff_iff]
    have h1 : maskBit (M 0) c = true ↔ eqOneMap f' (0, c) := by rw [hf']; rfl
    rw [h1, eqOneMap_iff_filter_card]
    have hdec := nbr_card_decomp rows 0 c
    simp only [hrows_eq] at hdec ⊢
    rw [hdec]
    have h01ne : (⟨0 + 1, by omega⟩ : Fin 2) ≠ 0 := by intro h; have hv := congrArg Fin.val h; simp at hv
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Nat.lt_add_one,
      rows, ↓reduceIte, h01ne, r0', canonRowFin, n2RowMasks]
    rw [maskBit_maskFromCounts]
    fin_cases c <;> simp
  have hM1 : M 1 = (n2RowMasks cr0 r1').2 := by
    apply hcheck; intro c; rw [Bool.eq_iff_iff]
    have h1 : maskBit (M 1) c = true ↔ eqOneMap f' (1, c) := by rw [hf']; rfl
    rw [h1, eqOneMap_iff_filter_card]
    have hdec := nbr_card_decomp rows 1 c
    simp only [hrows_eq] at hdec ⊢
    rw [hdec]
    have h10ne : (1 : Fin 2) ≠ 0 := by intro h; have hv := congrArg Fin.val h; simp at hv
    have h1sub : (⟨1 - 1, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
    simp only [Fin.val_one, Nat.zero_lt_one, ↓reduceDIte, show ¬ ((1 : ℕ) + 1 < 2) by omega, add_zero,
      rows, h10ne, h1sub, ↓reduceIte, r0', canonRowFin, n2RowMasks]
    rw [maskBit_maskFromCounts]
    fin_cases c <;> simp
  have hacc := n2_all_canon_acc cr0 r1'
  change minAcc (minTrans (minTrans 0 (M 0)) (M 1)) = true
  rw [hM0, hM1]
  exact hacc

/-! ### Pure Graph-Theoretic Refutation of Extra n = 3, 4 Orbits -/

lemma deg_eq_one_of_mask {n : ℕ} {M : Fin n → Fin 16} {f : Fin n × Fin 4 → Fin 4}
    (hf : eqOneMap f = decodeMask M) {i : Fin n} {c : Fin 4} (hp : maskBit (M i) c = true) :
    (Finset.univ.filter (fun q => IsNbr (i, c) q ∧ f q = f (i, c))).card = 1 := by
  rw [← eqOneMap_iff_filter_card, hf]; exact hp

lemma deg_ne_one_of_mask_false {n : ℕ} {M : Fin n → Fin 16} {f : Fin n × Fin 4 → Fin 4}
    (hf : eqOneMap f = decodeMask M) {i : Fin n} {c : Fin 4} (hp : maskBit (M i) c = false) :
    (Finset.univ.filter (fun q => IsNbr (i, c) q ∧ f q = f (i, c))).card ≠ 1 := by
  intro h1
  rw [← eqOneMap_iff_filter_card, hf] at h1
  change maskBit (M i) c = true at h1
  rw [hp] at h1; exact Bool.noConfusion h1

lemma triple_card_le_one {n : ℕ} (f : Fin n × Fin 4 → Fin 4)
    {p a b c : Fin n × Fin 4} (S : Finset (Fin n × Fin 4))
    (hsub : S ⊆ {a, b, c})
    (hm : ∀ x ∈ S, IsNbr p x ∧ f x = f p)
    (hab : IsNbr a b) (hac : IsNbr a c) (hbc : IsNbr b c)
    (hda : (Finset.univ.filter (fun q => IsNbr a q ∧ f q = f a)).card ≤ 1)
    (hdc : (Finset.univ.filter (fun q => IsNbr c q ∧ f q = f c)).card ≤ 1) :
    S.card ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hxm := hsub hx; have hym := hsub hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
  rcases hxm with rfl | rfl | rfl <;> rcases hym with rfl | rfl | rfl
  · exact hne rfl
  · exact not_both_sameColor_nbr f (hm _ hx) (hm _ hy) hab hda
  · exact not_both_sameColor_nbr f (hm _ hx) (hm _ hy) hac hda
  · exact not_both_sameColor_nbr f (hm _ hy) (hm _ hx) hab hda
  · exact hne rfl
  · exact not_both_sameColor_nbr f (hm _ hy) (hm _ hx) (isNbr_symm hbc) hdc
  · exact not_both_sameColor_nbr f (hm _ hx) (hm _ hy) (isNbr_symm hac) hdc
  · exact not_both_sameColor_nbr f (hm _ hx) (hm _ hy) (isNbr_symm hbc) hdc
  · exact hne rfl

lemma pair_card_le_one {n : ℕ} (f : Fin n × Fin 4 → Fin 4)
    {p a b : Fin n × Fin 4} (S : Finset (Fin n × Fin 4))
    (hsub : S ⊆ {a, b})
    (hm : ∀ x ∈ S, IsNbr p x ∧ f x = f p)
    (hab : IsNbr a b)
    (hda : (Finset.univ.filter (fun q => IsNbr a q ∧ f q = f a)).card ≤ 1) :
    S.card ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hxm := hsub hx; have hym := hsub hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm hym
  rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
  · exact hne rfl
  · exact not_both_sameColor_nbr f (hm _ hx) (hm _ hy) hab hda
  · exact not_both_sameColor_nbr f (hm _ hy) (hm _ hx) hab hda
  · exact hne rfl

lemma zero_corner_deg_zero {n : ℕ} {M : Fin n → Fin 16} {f : Fin n × Fin 4 → Fin 4}
    (hf : eqOneMap f = decodeMask M) {i : Fin n} {col : Fin 4} {a b c : Fin n × Fin 4}
    (hp0 : maskBit (M i) col = false)
    (hcov : ∀ q, IsNbr (i, col) q → q = a ∨ q = b ∨ q = c)
    (hab : IsNbr a b) (hac : IsNbr a c) (hbc : IsNbr b c)
    (hda : (Finset.univ.filter (fun q => IsNbr a q ∧ f q = f a)).card ≤ 1)
    (hdc : (Finset.univ.filter (fun q => IsNbr c q ∧ f q = f c)).card ≤ 1) :
    (Finset.univ.filter (fun q => IsNbr (i, col) q ∧ f q = f (i, col))).card = 0 := by
  have hle : (Finset.univ.filter (fun q => IsNbr (i, col) q ∧ f q = f (i, col))).card ≤ 1 := by
    apply triple_card_le_one f (p := (i, col)) (a := a) (b := b) (c := c) _ _ _ hab hac hbc hda hdc
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hcov q hq.1
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq; exact hq
  have hne1 := deg_ne_one_of_mask_false hf hp0
  omega

lemma not_nbr_sameColor_of_deg_zero {n : ℕ} {f : Fin n × Fin 4 → Fin 4}
    {p q : Fin n × Fin 4}
    (hq0 : (Finset.univ.filter (fun r => IsNbr q r ∧ f r = f q)).card = 0)
    (hnb : IsNbr p q) : f q ≠ f p := by
  intro heq
  have hmem : p ∈ Finset.univ.filter (fun r => IsNbr q r ∧ f r = f q) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨isNbr_symm hnb, heq.symm⟩
  have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
  omega

lemma corner_deg_le_two_of_one_nbr {n : ℕ} (f : Fin n × Fin 4 → Fin 4)
    {p a b c : Fin n × Fin 4}
    (hcov : ∀ q, IsNbr p q → q = a ∨ q = b ∨ q = c)
    (hab : IsNbr a b)
    (hda : (Finset.univ.filter (fun q => IsNbr a q ∧ f q = f a)).card ≤ 1) :
    (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
  let S := Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)
  change S.card ≤ 2
  have hsub : S ⊆ {a, b} ∪ {c} := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hcov q hq.1 with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  have h1 : (S ∩ {a, b}).card ≤ 1 := by
    apply pair_card_le_one f (p := p) (a := a) (b := b) _ Finset.inter_subset_right _ hab hda
    intro x hx; have hxS := (Finset.mem_inter.mp hx).1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
  have h2 : (S ∩ {c}).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
  have hsplit : S ⊆ (S ∩ {a, b}) ∪ (S ∩ {c}) := by
    intro q hq; rw [← Finset.inter_union_distrib_left]; exact Finset.mem_inter.mpr ⟨hq, hsub hq⟩
  calc S.card ≤ ((S ∩ {a, b}) ∪ (S ∩ {c})).card := Finset.card_le_card hsplit
    _ ≤ (S ∩ {a, b}).card + (S ∩ {c}).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add h1 h2

lemma fin3_nbr_cases (p q : Fin 3 × Fin 4) (h : IsNbr p q) :
    (q.1.val = p.1.val ∨ q.1.val + 1 = p.1.val ∨ p.1.val + 1 = q.1.val) ∧
    (q.2.val = p.2.val ∨ q.2.val + 1 = p.2.val ∨ p.2.val + 1 = q.2.val) ∧
    q ≠ p := by
  refine ⟨?_, ?_, fun heq => isNbr_irrefl p (heq ▸ h)⟩
  · unfold IsNbr at h; rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ | ⟨h1 | h1, _⟩
    · left; exact congrArg Fin.val h1.symm
    · right; right; exact h2
    · right; left; exact h2
    · right; right; exact h1
    · right; left; exact h1
  · unfold IsNbr at h; rcases h with ⟨_, h2 | h2⟩ | ⟨h1, _⟩ | ⟨_, h2 | h2⟩
    · right; right; exact h2
    · right; left; exact h2
    · left; exact congrArg Fin.val h1.symm
    · right; right; exact h2
    · right; left; exact h2

lemma fin4_nbr_cases (p q : Fin 4 × Fin 4) (h : IsNbr p q) :
    (q.1.val = p.1.val ∨ q.1.val + 1 = p.1.val ∨ p.1.val + 1 = q.1.val) ∧
    (q.2.val = p.2.val ∨ q.2.val + 1 = p.2.val ∨ p.2.val + 1 = q.2.val) ∧
    q ≠ p := by
  refine ⟨?_, ?_, fun heq => isNbr_irrefl p (heq ▸ h)⟩
  · unfold IsNbr at h; rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ | ⟨h1 | h1, _⟩
    · left; exact congrArg Fin.val h1.symm
    · right; right; exact h2
    · right; left; exact h2
    · right; right; exact h1
    · right; left; exact h1
  · unfold IsNbr at h; rcases h with ⟨_, h2 | h2⟩ | ⟨h1, _⟩ | ⟨_, h2 | h2⟩
    · right; right; exact h2
    · right; left; exact h2
    · left; exact congrArg Fin.val h1.symm
    · right; right; exact h2
    · right; left; exact h2

/-! #### ExtraTypeA: covers all 6 non-(2,13) n = 3 orbits -/

def ExtraTypeA (M : Fin 3 → Fin 16) : Prop :=
  Odd (Finset.univ.filter (fun p : Fin 3 × Fin 4 => maskBit (M p.1) p.2 = true)).card ∧
  maskBit (M 0) 2 = true ∧ maskBit (M 0) 3 = false ∧
  (maskBit (M 0) 0 = true ∨ maskBit (M 0) 1 = true) ∧
  maskBit (M 1) 1 = true ∧ maskBit (M 1) 2 = false ∧ maskBit (M 1) 3 = true ∧
  maskBit (M 2) 2 = true ∧ maskBit (M 2) 3 = false ∧
  (maskBit (M 2) 0 = true ∨ maskBit (M 2) 1 = true)

lemma not_realizable_of_extraA (M : Fin 3 → Fin 16) (hA : ExtraTypeA M) : ¬ Realizable M := by
  rcases hA with ⟨hodd, h02, h03, h001, h11, h12, h13, h22, h23, h201⟩
  rintro ⟨f, hf⟩
  have hd02 := deg_eq_one_of_mask hf h02
  have hd11 := deg_eq_one_of_mask hf h11
  have hd13 := deg_eq_one_of_mask hf h13
  have hd22 := deg_eq_one_of_mask hf h22
  have hd03 : (Finset.univ.filter (fun q => IsNbr ((0 : Fin 3), (3 : Fin 4)) q ∧ f q = f (0, 3))).card = 0 := by
    apply zero_corner_deg_zero hf h03 (a := (0, 2)) (b := (1, 2)) (c := (1, 3))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have hd23 : (Finset.univ.filter (fun q => IsNbr ((2 : Fin 3), (3 : Fin 4)) q ∧ f q = f (2, 3))).card = 0 := by
    apply zero_corner_deg_zero hf h23 (a := (2, 2)) (b := (1, 2)) (c := (1, 3))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have hle_other : ∀ p : Fin 3 × Fin 4, p ≠ (1, 2) →
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
    rintro ⟨i, c⟩ hne
    fin_cases i <;> fin_cases c <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · apply corner_deg_le_two_of_one_nbr f (a := (1, 1)) (b := (0, 1)) (c := (1, 0))
      · decide
      · decide
      · omega
    · by_cases hm : maskBit (M 0) 1 = true
      · have h1 := deg_eq_one_of_mask hf hm; omega
      · have h00 : maskBit (M 0) 0 = true := by rcases h001 with h | h; exact h; exact absurd h hm
        have hd00 := deg_eq_one_of_mask hf h00
        apply clique_neighborhood_deg_le_two f (0, 1) (0, 0) (1, 0) (1, 1) (0, 2) (1, 2)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
    · omega
    · omega
    · rcases h001 with h00 | h01 <;> rcases h201 with h20 | h21
      · have hd00 := deg_eq_one_of_mask hf h00; have hd20 := deg_eq_one_of_mask hf h20
        apply clique_neighborhood_deg_le_two f (1, 0) (0, 0) (0, 1) (1, 1) (2, 0) (2, 1)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
      · have hd00 := deg_eq_one_of_mask hf h00; have hd21 := deg_eq_one_of_mask hf h21
        apply clique_neighborhood_deg_le_two f (1, 0) (0, 0) (0, 1) (1, 1) (2, 1) (2, 0)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
      · have hd01 := deg_eq_one_of_mask hf h01; have hd20 := deg_eq_one_of_mask hf h20
        apply clique_neighborhood_deg_le_two f (1, 0) (0, 1) (0, 0) (1, 1) (2, 0) (2, 1)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
      · have hd01 := deg_eq_one_of_mask hf h01; have hd21 := deg_eq_one_of_mask hf h21
        apply clique_neighborhood_deg_le_two f (1, 0) (0, 1) (0, 0) (1, 1) (2, 1) (2, 0)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
    · omega
    · exact absurd rfl hne
    · omega
    · apply corner_deg_le_two_of_one_nbr f (a := (1, 1)) (b := (2, 1)) (c := (1, 0))
      · decide
      · decide
      · omega
    · by_cases hm : maskBit (M 2) 1 = true
      · have h1 := deg_eq_one_of_mask hf hm; omega
      · have h20 : maskBit (M 2) 0 = true := by rcases h201 with h | h; exact h; exact absurd h hm
        have hd20 := deg_eq_one_of_mask hf h20
        apply clique_neighborhood_deg_le_two f (2, 1) (2, 0) (1, 0) (1, 1) (2, 2) (1, 2)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
    · omega
    · omega
  let N12 := Finset.univ.filter (fun q : Fin 3 × Fin 4 => IsNbr (1, 2) q ∧ f q = f (1, 2))
  have hge3 : 3 ≤ N12.card := by
    by_contra hle2
    have hall : ∀ p : Fin 3 × Fin 4, (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
      intro p
      by_cases hp : p = (1, 2)
      · subst hp; change N12.card ≤ 2; omega
      · exact hle_other p hp
    have heven := even_card_deg_one_of_le_two f hall
    have hcard :
        (Finset.univ.filter (fun p : Fin 3 × Fin 4 =>
          (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card =
        (Finset.univ.filter (fun p : Fin 3 × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← eqOneMap_iff_filter_card, hf]; rfl
    rw [hcard] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hcov12 : ∀ q : Fin 3 × Fin 4, IsNbr (1, 2) q →
      q = (0, 1) ∨ q = (0, 2) ∨ q = (0, 3) ∨ q = (1, 1) ∨
      q = (1, 3) ∨ q = (2, 1) ∨ q = (2, 2) ∨ q = (2, 3) := by decide
  have h03_not : ((0 : Fin 3), (3 : Fin 4)) ∉ N12 := by
    intro hmem; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact not_nbr_sameColor_of_deg_zero hd03 hmem.1 hmem.2
  have h23_not : ((2 : Fin 3), (3 : Fin 4)) ∉ N12 := by
    intro hmem; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact not_nbr_sameColor_of_deg_zero hd23 hmem.1 hmem.2
  have h11_not : ((1 : Fin 3), (1 : Fin 4)) ∉ N12 := by
    intro h11m
    have hsub : N12 ⊆ {((1 : Fin 3), (1 : Fin 4)), (1, 3)} := by
      intro q hq
      have hqm := hq; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at hqm
      have h11m' := h11m; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at h11m'
      rcases hcov12 q hqm.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact not_both_sameColor_nbr f h11m' hqm (by decide) (by omega)
      · exfalso; exact not_both_sameColor_nbr f h11m' hqm (by decide) (by omega)
      · exact absurd hq h03_not
      · simp
      · simp
      · exfalso; exact not_both_sameColor_nbr f h11m' hqm (by decide) (by omega)
      · exfalso; exact not_both_sameColor_nbr f h11m' hqm (by decide) (by omega)
      · exact absurd hq h23_not
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    omega
  have hA_card : (N12 ∩ {((0 : Fin 3), (2 : Fin 4)), (0, 1)}).card ≤ 1 := by
    apply pair_card_le_one f (p := (1, 2)) (a := (0, 2)) (b := (0, 1)) _ Finset.inter_subset_right _ (by decide) (by omega)
    intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
  have hB_card : (N12 ∩ {((1 : Fin 3), (3 : Fin 4))}).card ≤ 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
  have hC_card : (N12 ∩ {((2 : Fin 3), (2 : Fin 4)), (2, 1)}).card ≤ 1 := by
    apply pair_card_le_one f (p := (1, 2)) (a := (2, 2)) (b := (2, 1)) _ Finset.inter_subset_right _ (by decide) (by omega)
    intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
  have hcover : N12 ⊆ (N12 ∩ {((0 : Fin 3), (2 : Fin 4)), (0, 1)}) ∪
      ((N12 ∩ {((1 : Fin 3), (3 : Fin 4))}) ∪ (N12 ∩ {((2 : Fin 3), (2 : Fin 4)), (2, 1)})) := by
    intro q hq
    have hqm := hq; simp only [N12, Finset.mem_filter, Finset.mem_univ, true_and] at hqm
    rcases hcov12 q hqm.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
    · exact absurd hq h03_not
    · exact absurd hq h11_not
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩))
    · exact absurd hq h23_not
  have hsum : N12.card ≤ (N12 ∩ {((0 : Fin 3), (2 : Fin 4)), (0, 1)}).card +
      (N12 ∩ {((1 : Fin 3), (3 : Fin 4))}).card +
      (N12 ∩ {((2 : Fin 3), (2 : Fin 4)), (2, 1)}).card := by
    calc N12.card
        ≤ _ := Finset.card_le_card hcover
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ _ + (_ + _) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = _ := by omega
  have hB1 : (N12 ∩ {((1 : Fin 3), (3 : Fin 4))}).card = 1 := by omega
  have hA1 : (N12 ∩ {((0 : Fin 3), (2 : Fin 4)), (0, 1)}).card = 1 := by omega
  have hC1 : (N12 ∩ {((2 : Fin 3), (2 : Fin 4)), (2, 1)}).card = 1 := by omega
  have h13_in : ((1 : Fin 3), (3 : Fin 4)) ∈ N12 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (N12 ∩ {((1 : Fin 3), (3 : Fin 4))}).card)
    have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_singleton] at hx2; rwa [hx2] at hx1
  have hf13 : f (1, 3) = f (1, 2) := (Finset.mem_filter.mp h13_in).2.2
  have h02_not : ((0 : Fin 3), (2 : Fin 4)) ∉ N12 := by
    intro h02m
    exact not_both_sameColor_nbr f (Finset.mem_filter.mp h13_in).2 (Finset.mem_filter.mp h02m).2 (by decide) (by omega)
  have h22_not : ((2 : Fin 3), (2 : Fin 4)) ∉ N12 := by
    intro h22m
    exact not_both_sameColor_nbr f (Finset.mem_filter.mp h13_in).2 (Finset.mem_filter.mp h22m).2 (by decide) (by omega)
  have h01_in : ((0 : Fin 3), (1 : Fin 4)) ∈ N12 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (N12 ∩ {((0 : Fin 3), (2 : Fin 4)), (0, 1)}).card)
    have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact absurd hx1 h02_not
    · exact hx1
  have h21_in : ((2 : Fin 3), (1 : Fin 4)) ∈ N12 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (N12 ∩ {((2 : Fin 3), (2 : Fin 4)), (2, 1)}).card)
    have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact absurd hx1 h22_not
    · exact hx1
  have hf01 : f (0, 1) = f (1, 2) := (Finset.mem_filter.mp h01_in).2.2
  have hf21 : f (2, 1) = f (1, 2) := (Finset.mem_filter.mp h21_in).2.2
  have hf02_ne : f (0, 2) ≠ f (1, 2) := fun heq => h02_not (by simp [N12, heq]; decide)
  have hf22_ne : f (2, 2) ≠ f (1, 2) := fun heq => h22_not (by simp [N12, heq]; decide)
  have hcov02 : ∀ q : Fin 3 × Fin 4, IsNbr (0, 2) q →
      q = (0, 1) ∨ q = (0, 3) ∨ q = (1, 1) ∨ q = (1, 2) ∨ q = (1, 3) := by decide
  have hf02_eq : f (0, 2) = f (1, 1) := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun q => IsNbr ((0 : Fin 3), (2 : Fin 4)) q ∧ f q = f (0, 2))).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hcov02 q hq.1 with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact hf02_ne (hq.2.symm.trans hf01)
    · exfalso; exact not_nbr_sameColor_of_deg_zero hd03 hq.1 hq.2
    · exact hq.2.symm
    · exfalso; exact hf02_ne hq.2.symm
    · exfalso; exact hf02_ne (hq.2.symm.trans hf13)
  have hcov22 : ∀ q : Fin 3 × Fin 4, IsNbr (2, 2) q →
      q = (1, 1) ∨ q = (1, 2) ∨ q = (1, 3) ∨ q = (2, 1) ∨ q = (2, 3) := by decide
  have hf22_eq : f (2, 2) = f (1, 1) := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun q => IsNbr ((2 : Fin 3), (2 : Fin 4)) q ∧ f q = f (2, 2))).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hcov22 q hq.1 with rfl | rfl | rfl | rfl | rfl
    · exact hq.2.symm
    · exfalso; exact hf22_ne hq.2.symm
    · exfalso; exact hf22_ne (hq.2.symm.trans hf13)
    · exfalso; exact hf22_ne (hq.2.symm.trans hf21)
    · exfalso; exact not_nbr_sameColor_of_deg_zero hd23 hq.1 hq.2
  have hsub11 : ({((0 : Fin 3), (2 : Fin 4)), (2, 2)} : Finset (Fin 3 × Fin 4)) ⊆
      Finset.univ.filter (fun q => IsNbr ((1 : Fin 3), (1 : Fin 4)) q ∧ f q = f (1, 1)) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hq with rfl | rfl
    · exact ⟨by decide, hf02_eq⟩
    · exact ⟨by decide, hf22_eq⟩
  have hcard11 := Finset.card_le_card hsub11
  rw [Finset.card_pair (by decide)] at hcard11
  omega

/-! #### ExtraTypeB3: covers (2, 13, 2) and (2, 13, 14) -/

def ExtraTypeB3 (M : Fin 3 → Fin 16) : Prop :=
  M 0 = 2 ∧ M 1 = 13 ∧ (M 2 = 2 ∨ M 2 = 14)

lemma not_realizable_of_extraB3 (M : Fin 3 → Fin 16) (hB : ExtraTypeB3 M) : ¬ Realizable M := by
  rcases hB with ⟨hM0, hM1, hM2⟩
  rintro ⟨f, hf⟩
  have hodd : Odd (Finset.univ.filter (fun p : Fin 3 × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
    rw [total_pop_eq_sum, Fin.sum_univ_three, hM0, hM1]
    rcases hM2 with h | h <;> (rw [h]; decide)
  have h00 : maskBit (M 0) 0 = false := by rw [hM0]; decide
  have h01 : maskBit (M 0) 1 = true := by rw [hM0]; decide
  have h02 : maskBit (M 0) 2 = false := by rw [hM0]; decide
  have h03 : maskBit (M 0) 3 = false := by rw [hM0]; decide
  have h10 : maskBit (M 1) 0 = true := by rw [hM1]; decide
  have h12 : maskBit (M 1) 2 = true := by rw [hM1]; decide
  have h13 : maskBit (M 1) 3 = true := by rw [hM1]; decide
  have h20 : maskBit (M 2) 0 = false := by rcases hM2 with h | h <;> (rw [h]; decide)
  have h21 : maskBit (M 2) 1 = true := by rcases hM2 with h | h <;> (rw [h]; decide)
  have hd01 := deg_eq_one_of_mask hf h01
  have hd10 := deg_eq_one_of_mask hf h10
  have hd12 := deg_eq_one_of_mask hf h12
  have hd13 := deg_eq_one_of_mask hf h13
  have hd21 := deg_eq_one_of_mask hf h21
  have hd00 : (Finset.univ.filter (fun q => IsNbr ((0 : Fin 3), (0 : Fin 4)) q ∧ f q = f (0, 0))).card = 0 := by
    apply zero_corner_deg_zero hf h00 (a := (0, 1)) (b := (1, 1)) (c := (1, 0))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have hd03 : (Finset.univ.filter (fun q => IsNbr ((0 : Fin 3), (3 : Fin 4)) q ∧ f q = f (0, 3))).card = 0 := by
    apply zero_corner_deg_zero hf h03 (a := (1, 2)) (b := (0, 2)) (c := (1, 3))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have hd20 : (Finset.univ.filter (fun q => IsNbr ((2 : Fin 3), (0 : Fin 4)) q ∧ f q = f (2, 0))).card = 0 := by
    apply zero_corner_deg_zero hf h20 (a := (1, 0)) (b := (1, 1)) (c := (2, 1))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have h02_forces_13 : f (0, 2) = f (1, 1) → f (1, 3) = f (1, 1) := by
    intro heq
    let S02 := Finset.univ.filter (fun q => IsNbr ((0 : Fin 3), (2 : Fin 4)) q ∧ f q = f (0, 2))
    have h11_mem : ((1 : Fin 3), (1 : Fin 4)) ∈ S02 := by simp [S02, heq]; decide
    have hne1 := deg_ne_one_of_mask_false hf h02
    have hgt1 : 1 < S02.card := by
      have hpos := Finset.card_pos.mpr ⟨(1, 1), h11_mem⟩
      change S02.card ≠ 1 at hne1; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
    have hother : ∃ q ∈ S02, q ≠ (1, 1) := by
      by_cases hx1 : x = (1, 1)
      · exact ⟨y, hy, fun h => hxy (hx1.trans h.symm)⟩
      · exact ⟨x, hx, hx1⟩
    obtain ⟨q, hq, hqne⟩ := hother
    simp only [S02, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hcov02 : ∀ q : Fin 3 × Fin 4, IsNbr (0, 2) q →
        q = (0, 1) ∨ q = (0, 3) ∨ q = (1, 1) ∨ q = (1, 2) ∨ q = (1, 3) := by decide
    rcases hcov02 q hq.1 with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact not_both_sameColor_nbr f hq ⟨by decide, heq.symm⟩ (by decide) (by omega)
    · exfalso; exact not_nbr_sameColor_of_deg_zero hd03 hq.1 hq.2
    · exact absurd rfl hqne
    · exfalso; exact not_both_sameColor_nbr f hq ⟨by decide, heq.symm⟩ (by decide) (by omega)
    · exact hq.2.trans heq
  have hcov11 : ∀ q : Fin 3 × Fin 4, IsNbr (1, 1) q →
      q = (0, 0) ∨ q = (0, 1) ∨ q = (0, 2) ∨ q = (1, 0) ∨
      q = (1, 2) ∨ q = (2, 0) ∨ q = (2, 1) ∨ q = (2, 2) := by decide
  have hle : ∀ p : Fin 3 × Fin 4,
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
    rintro ⟨i, c⟩
    fin_cases i <;> fin_cases c <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · omega
    · omega
    · apply clique_neighborhood_deg_le_two f (0, 2) (0, 1) (1, 1) (1, 2) (1, 3) (0, 3)
      · decide
      · decide
      · omega
      · decide
      · omega
      · decide
      · omega
    · omega
    · omega
    · -- p = (1, 1)
      let N11 := Finset.univ.filter (fun q : Fin 3 × Fin 4 => IsNbr (1, 1) q ∧ f q = f (1, 1))
      change N11.card ≤ 2
      have h00_not : ((0 : Fin 3), (0 : Fin 4)) ∉ N11 := fun hm =>
        not_nbr_sameColor_of_deg_zero hd00 (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2
      have h20_not : ((2 : Fin 3), (0 : Fin 4)) ∉ N11 := fun hm =>
        not_nbr_sameColor_of_deg_zero hd20 (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2
      by_cases h22m : ((2 : Fin 3), (2 : Fin 4)) ∈ N11
      · have hf22 : f (2, 2) = f (1, 1) := (Finset.mem_filter.mp h22m).2.2
        have h12_not : ((1 : Fin 3), (2 : Fin 4)) ∉ N11 := fun hm =>
          not_both_sameColor_nbr f (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp h22m).2 (by decide) (by omega)
        have h21_not : ((2 : Fin 3), (1 : Fin 4)) ∉ N11 := fun hm =>
          not_both_sameColor_nbr f (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp h22m).2 (by decide) (by omega)
        have h02_not : ((0 : Fin 3), (2 : Fin 4)) ∉ N11 := by
          intro h02m
          have hf02 : f (0, 2) = f (1, 1) := (Finset.mem_filter.mp h02m).2.2
          have hf13 := h02_forces_13 hf02
          rcases hM2 with hM2_2 | hM2_14
          · have h22_0 : maskBit (M 2) 2 = false := by rw [hM2_2]; decide
            have h23_0 : maskBit (M 2) 3 = false := by rw [hM2_2]; decide
            have hd23 : (Finset.univ.filter (fun q => IsNbr ((2 : Fin 3), (3 : Fin 4)) q ∧ f q = f (2, 3))).card = 0 := by
              apply zero_corner_deg_zero hf h23_0 (a := (1, 2)) (b := (2, 2)) (c := (1, 3))
              · decide
              · decide
              · decide
              · decide
              · omega
              · omega
            have hsub13 : ({((0 : Fin 3), (2 : Fin 4)), (2, 2)} : Finset (Fin 3 × Fin 4)) ⊆
                Finset.univ.filter (fun q => IsNbr ((1 : Fin 3), (3 : Fin 4)) q ∧ f q = f (1, 3)) := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hq with rfl | rfl
              · exact ⟨by decide, hf02.trans hf13.symm⟩
              · exact ⟨by decide, hf22.trans hf13.symm⟩
            have hc := Finset.card_le_card hsub13
            rw [Finset.card_pair (by decide)] at hc
            omega
          · have h22_1 : maskBit (M 2) 2 = true := by rw [hM2_14]; decide
            have hd22 := deg_eq_one_of_mask hf h22_1
            have hsub22 : ({((1 : Fin 3), (1 : Fin 4)), (1, 3)} : Finset (Fin 3 × Fin 4)) ⊆
                Finset.univ.filter (fun q => IsNbr ((2 : Fin 3), (2 : Fin 4)) q ∧ f q = f (2, 2)) := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hq with rfl | rfl
              · exact ⟨by decide, hf22.symm⟩
              · exact ⟨by decide, hf13.trans hf22.symm⟩
            have hc := Finset.card_le_card hsub22
            rw [Finset.card_pair (by decide)] at hc
            omega
        have hsub : N11 ⊆ (N11 ∩ {((0 : Fin 3), (1 : Fin 4)), (1, 0)}) ∪ (N11 ∩ {((2 : Fin 3), (2 : Fin 4))}) := by
          intro q hq
          have hqm := hq; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hqm
          rcases hcov11 q hqm.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hq h00_not
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h02_not
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h12_not
          · exact absurd hq h20_not
          · exact absurd hq h21_not
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
        have h1 : (N11 ∩ {((0 : Fin 3), (1 : Fin 4)), (1, 0)}).card ≤ 1 := by
          apply pair_card_le_one f (p := (1, 1)) (a := (0, 1)) (b := (1, 0)) _ Finset.inter_subset_right _ (by decide) (by omega)
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
        have h2 : (N11 ∩ {((2 : Fin 3), (2 : Fin 4))}).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
        calc N11.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add h1 h2
      · have hsub : N11 ⊆ (N11 ∩ {((0 : Fin 3), (1 : Fin 4)), (0, 2), (1, 2)}) ∪
            (N11 ∩ {((1 : Fin 3), (0 : Fin 4)), (2, 1)}) := by
          intro q hq
          have hqm := hq; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hqm
          rcases hcov11 q hqm.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hq h00_not
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h20_not
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h22m
        have h1 : (N11 ∩ {((0 : Fin 3), (1 : Fin 4)), (0, 2), (1, 2)}).card ≤ 1 := by
          apply triple_card_le_one f (p := (1, 1)) (a := (0, 1)) (b := (0, 2)) (c := (1, 2)) _ Finset.inter_subset_right _ (by decide) (by decide) (by decide) (by omega) (by omega)
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
        have h2 : (N11 ∩ {((1 : Fin 3), (0 : Fin 4)), (2, 1)}).card ≤ 1 := by
          apply pair_card_le_one f (p := (1, 1)) (a := (1, 0)) (b := (2, 1)) _ Finset.inter_subset_right _ (by decide) (by omega)
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
        calc N11.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    · omega
    · omega
    · omega
    · omega
    · rcases hM2 with hM2_2 | hM2_14
      · apply clique_neighborhood_deg_le_two f (2, 2) (2, 1) (1, 1) (1, 2) (1, 3) (2, 3)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
      · have h22_1 : maskBit (M 2) 2 = true := by rw [hM2_14]; decide
        have hd22 := deg_eq_one_of_mask hf h22_1; omega
    · rcases hM2 with hM2_2 | hM2_14
      · have h23_0 : maskBit (M 2) 3 = false := by rw [hM2_2]; decide
        have hd23 : (Finset.univ.filter (fun q => IsNbr ((2 : Fin 3), (3 : Fin 4)) q ∧ f q = f (2, 3))).card = 0 := by
          apply zero_corner_deg_zero hf h23_0 (a := (1, 2)) (b := (2, 2)) (c := (1, 3))
          · decide
          · decide
          · decide
          · decide
          · omega
          · omega
        omega
      · have h23_1 : maskBit (M 2) 3 = true := by rw [hM2_14]; decide
        have hd23 := deg_eq_one_of_mask hf h23_1; omega
  have heven := even_card_deg_one_of_le_two f hle
  have hcard :
      (Finset.univ.filter (fun p : Fin 3 × Fin 4 =>
        (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card =
      (Finset.univ.filter (fun p : Fin 3 × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eqOneMap_iff_filter_card, hf]; rfl
  rw [hcard] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-! #### ExtraTypeB4: covers all 3 extra n = 4 orbits (2,13,6,14), (2,13,14,6), (2,13,14,10) -/

def ExtraTypeB4 (M : Fin 4 → Fin 16) : Prop :=
  M 0 = 2 ∧ M 1 = 13 ∧
  ((M 2 = 6 ∧ M 3 = 14) ∨ (M 2 = 14 ∧ M 3 = 6) ∨ (M 2 = 14 ∧ M 3 = 10))

lemma not_realizable_of_extraB4 (M : Fin 4 → Fin 16) (hB : ExtraTypeB4 M) : ¬ Realizable M := by
  rcases hB with ⟨hM0, hM1, hM23⟩
  rintro ⟨f, hf⟩
  have hodd : Odd (Finset.univ.filter (fun p : Fin 4 × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
    rw [total_pop_eq_sum, Fin.sum_univ_four, hM0, hM1]
    rcases hM23 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> (rw [h2, h3]; decide)
  have h00 : maskBit (M 0) 0 = false := by rw [hM0]; decide
  have h01 : maskBit (M 0) 1 = true := by rw [hM0]; decide
  have h02 : maskBit (M 0) 2 = false := by rw [hM0]; decide
  have h03 : maskBit (M 0) 3 = false := by rw [hM0]; decide
  have h10 : maskBit (M 1) 0 = true := by rw [hM1]; decide
  have h12 : maskBit (M 1) 2 = true := by rw [hM1]; decide
  have h13 : maskBit (M 1) 3 = true := by rw [hM1]; decide
  have h20 : maskBit (M 2) 0 = false := by rcases hM23 with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;> (rw [h2]; decide)
  have h21 : maskBit (M 2) 1 = true := by rcases hM23 with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;> (rw [h2]; decide)
  have h22 : maskBit (M 2) 2 = true := by rcases hM23 with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;> (rw [h2]; decide)
  have h30 : maskBit (M 3) 0 = false := by rcases hM23 with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ <;> (rw [h3]; decide)
  have h31 : maskBit (M 3) 1 = true := by rcases hM23 with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ <;> (rw [h3]; decide)
  have hd01 := deg_eq_one_of_mask hf h01
  have hd10 := deg_eq_one_of_mask hf h10
  have hd12 := deg_eq_one_of_mask hf h12
  have hd13 := deg_eq_one_of_mask hf h13
  have hd21 := deg_eq_one_of_mask hf h21
  have hd22 := deg_eq_one_of_mask hf h22
  have hd31 := deg_eq_one_of_mask hf h31
  have hd00 : (Finset.univ.filter (fun q => IsNbr ((0 : Fin 4), (0 : Fin 4)) q ∧ f q = f (0, 0))).card = 0 := by
    apply zero_corner_deg_zero hf h00 (a := (0, 1)) (b := (1, 1)) (c := (1, 0))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have hd03 : (Finset.univ.filter (fun q => IsNbr ((0 : Fin 4), (3 : Fin 4)) q ∧ f q = f (0, 3))).card = 0 := by
    apply zero_corner_deg_zero hf h03 (a := (1, 2)) (b := (0, 2)) (c := (1, 3))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have hd30 : (Finset.univ.filter (fun q => IsNbr ((3 : Fin 4), (0 : Fin 4)) q ∧ f q = f (3, 0))).card = 0 := by
    apply zero_corner_deg_zero hf h30 (a := (2, 1)) (b := (2, 0)) (c := (3, 1))
    · decide
    · decide
    · decide
    · decide
    · omega
    · omega
  have h02_forces_13 : f (0, 2) = f (1, 1) → f (1, 3) = f (1, 1) := by
    intro heq
    let S02 := Finset.univ.filter (fun q => IsNbr ((0 : Fin 4), (2 : Fin 4)) q ∧ f q = f (0, 2))
    have h11_mem : ((1 : Fin 4), (1 : Fin 4)) ∈ S02 := by simp [S02, heq]; decide
    have hne1 := deg_ne_one_of_mask_false hf h02
    have hgt1 : 1 < S02.card := by
      have hpos := Finset.card_pos.mpr ⟨(1, 1), h11_mem⟩
      change S02.card ≠ 1 at hne1; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
    have hother : ∃ q ∈ S02, q ≠ (1, 1) := by
      by_cases hx1 : x = (1, 1)
      · exact ⟨y, hy, fun h => hxy (hx1.trans h.symm)⟩
      · exact ⟨x, hx, hx1⟩
    obtain ⟨q, hq, hqne⟩ := hother
    simp only [S02, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hcov02 : ∀ q : Fin 4 × Fin 4, IsNbr (0, 2) q →
        q = (0, 1) ∨ q = (0, 3) ∨ q = (1, 1) ∨ q = (1, 2) ∨ q = (1, 3) := by decide
    rcases hcov02 q hq.1 with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact not_both_sameColor_nbr f hq ⟨by decide, heq.symm⟩ (by decide) (by omega)
    · exfalso; exact not_nbr_sameColor_of_deg_zero hd03 hq.1 hq.2
    · exact absurd rfl hqne
    · exfalso; exact not_both_sameColor_nbr f hq ⟨by decide, heq.symm⟩ (by decide) (by omega)
    · exact hq.2.trans heq
  have h20_forces_31 : f (2, 0) = f (1, 1) → f (3, 1) = f (1, 1) := by
    intro heq
    let S20 := Finset.univ.filter (fun q => IsNbr ((2 : Fin 4), (0 : Fin 4)) q ∧ f q = f (2, 0))
    have h11_mem : ((1 : Fin 4), (1 : Fin 4)) ∈ S20 := by simp [S20, heq]; decide
    have hne1 := deg_ne_one_of_mask_false hf h20
    have hgt1 : 1 < S20.card := by
      have hpos := Finset.card_pos.mpr ⟨(1, 1), h11_mem⟩
      change S20.card ≠ 1 at hne1; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
    have hother : ∃ q ∈ S20, q ≠ (1, 1) := by
      by_cases hx1 : x = (1, 1)
      · exact ⟨y, hy, fun h => hxy (hx1.trans h.symm)⟩
      · exact ⟨x, hx, hx1⟩
    obtain ⟨q, hq, hqne⟩ := hother
    simp only [S20, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hcov20 : ∀ q : Fin 4 × Fin 4, IsNbr (2, 0) q →
        q = (1, 0) ∨ q = (1, 1) ∨ q = (2, 1) ∨ q = (3, 0) ∨ q = (3, 1) := by decide
    rcases hcov20 q hq.1 with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact not_both_sameColor_nbr f hq ⟨by decide, heq.symm⟩ (by decide) (by omega)
    · exact absurd rfl hqne
    · exfalso; exact not_both_sameColor_nbr f hq ⟨by decide, heq.symm⟩ (by decide) (by omega)
    · exfalso; exact not_nbr_sameColor_of_deg_zero hd30 hq.1 hq.2
    · exact hq.2.trans heq
  have hcov11 : ∀ q : Fin 4 × Fin 4, IsNbr (1, 1) q →
      q = (0, 0) ∨ q = (0, 1) ∨ q = (0, 2) ∨ q = (1, 0) ∨
      q = (1, 2) ∨ q = (2, 0) ∨ q = (2, 1) ∨ q = (2, 2) := by decide
  have hle : ∀ p : Fin 4 × Fin 4,
      (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card ≤ 2 := by
    rintro ⟨i, c⟩
    fin_cases i <;> fin_cases c <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · omega
    · omega
    · apply clique_neighborhood_deg_le_two f (0, 2) (0, 1) (1, 1) (1, 2) (1, 3) (0, 3)
      · decide
      · decide
      · omega
      · decide
      · omega
      · decide
      · omega
    · omega
    · omega
    · -- p = (1, 1)
      let N11 := Finset.univ.filter (fun q : Fin 4 × Fin 4 => IsNbr (1, 1) q ∧ f q = f (1, 1))
      change N11.card ≤ 2
      have h00_not : ((0 : Fin 4), (0 : Fin 4)) ∉ N11 := fun hm =>
        not_nbr_sameColor_of_deg_zero hd00 (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2
      by_cases h22m : ((2 : Fin 4), (2 : Fin 4)) ∈ N11
      · have hf22 : f (2, 2) = f (1, 1) := (Finset.mem_filter.mp h22m).2.2
        have h12_not : ((1 : Fin 4), (2 : Fin 4)) ∉ N11 := fun hm =>
          not_both_sameColor_nbr f (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp h22m).2 (by decide) (by omega)
        have h21_not : ((2 : Fin 4), (1 : Fin 4)) ∉ N11 := fun hm =>
          not_both_sameColor_nbr f (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp h22m).2 (by decide) (by omega)
        have h02_not : ((0 : Fin 4), (2 : Fin 4)) ∉ N11 := by
          intro h02m
          have hf13 := h02_forces_13 (Finset.mem_filter.mp h02m).2.2
          have hsub22 : ({((1 : Fin 4), (1 : Fin 4)), (1, 3)} : Finset (Fin 4 × Fin 4)) ⊆
              Finset.univ.filter (fun q => IsNbr ((2 : Fin 4), (2 : Fin 4)) q ∧ f q = f (2, 2)) := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hq with rfl | rfl
            · exact ⟨by decide, hf22.symm⟩
            · exact ⟨by decide, hf13.trans hf22.symm⟩
          have hc := Finset.card_le_card hsub22
          rw [Finset.card_pair (by decide)] at hc
          omega
        have h20_not : ((2 : Fin 4), (0 : Fin 4)) ∉ N11 := by
          intro h20m
          have hf31 := h20_forces_31 (Finset.mem_filter.mp h20m).2.2
          have hsub22 : ({((1 : Fin 4), (1 : Fin 4)), (3, 1)} : Finset (Fin 4 × Fin 4)) ⊆
              Finset.univ.filter (fun q => IsNbr ((2 : Fin 4), (2 : Fin 4)) q ∧ f q = f (2, 2)) := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hq with rfl | rfl
            · exact ⟨by decide, hf22.symm⟩
            · exact ⟨by decide, hf31.trans hf22.symm⟩
          have hc := Finset.card_le_card hsub22
          rw [Finset.card_pair (by decide)] at hc
          omega
        have hsub : N11 ⊆ (N11 ∩ {((0 : Fin 4), (1 : Fin 4)), (1, 0)}) ∪ (N11 ∩ {((2 : Fin 4), (2 : Fin 4))}) := by
          intro q hq
          have hqm := hq; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hqm
          rcases hcov11 q hqm.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hq h00_not
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h02_not
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h12_not
          · exact absurd hq h20_not
          · exact absurd hq h21_not
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
        have h1 : (N11 ∩ {((0 : Fin 4), (1 : Fin 4)), (1, 0)}).card ≤ 1 := by
          apply pair_card_le_one f (p := (1, 1)) (a := (0, 1)) (b := (1, 0)) _ Finset.inter_subset_right _ (by decide) (by omega)
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
        have h2 : (N11 ∩ {((2 : Fin 4), (2 : Fin 4))}).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
        calc N11.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add h1 h2
      · have hsub : N11 ⊆ (N11 ∩ {((0 : Fin 4), (1 : Fin 4)), (0, 2), (1, 2)}) ∪
            (N11 ∩ {((1 : Fin 4), (0 : Fin 4)), (2, 0), (2, 1)}) := by
          intro q hq
          have hqm := hq; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hqm
          rcases hcov11 q hqm.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hq h00_not
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hq, by simp⟩)
          · exact absurd hq h22m
        have h1 : (N11 ∩ {((0 : Fin 4), (1 : Fin 4)), (0, 2), (1, 2)}).card ≤ 1 := by
          apply triple_card_le_one f (p := (1, 1)) (a := (0, 1)) (b := (0, 2)) (c := (1, 2)) _ Finset.inter_subset_right _ (by decide) (by decide) (by decide) (by omega) (by omega)
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
        have h2 : (N11 ∩ {((1 : Fin 4), (0 : Fin 4)), (2, 0), (2, 1)}).card ≤ 1 := by
          apply triple_card_le_one f (p := (1, 1)) (a := (1, 0)) (b := (2, 0)) (c := (2, 1)) _ Finset.inter_subset_right _ (by decide) (by decide) (by decide) (by omega) (by omega)
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1; simp only [N11, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
        calc N11.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    · omega
    · omega
    · apply clique_neighborhood_deg_le_two f (2, 0) (1, 0) (1, 1) (2, 1) (3, 1) (3, 0)
      · decide
      · decide
      · omega
      · decide
      · omega
      · decide
      · omega
    · omega
    · omega
    · rcases hM23 with ⟨h2, h3⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
      · have h32 : maskBit (M 3) 2 = true := by rw [h3]; decide
        have hd32 := deg_eq_one_of_mask hf h32
        apply clique_neighborhood_deg_le_two f (2, 3) (1, 2) (1, 3) (2, 2) (3, 2) (3, 3)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
      · have h23 : maskBit (M 2) 3 = true := by rw [h2]; decide
        have hd23 := deg_eq_one_of_mask hf h23; omega
      · have h23 : maskBit (M 2) 3 = true := by rw [h2]; decide
        have hd23 := deg_eq_one_of_mask hf h23; omega
    · omega
    · omega
    · rcases hM23 with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨h2, h3⟩
      · have h32 : maskBit (M 3) 2 = true := by rw [h3]; decide
        have hd32 := deg_eq_one_of_mask hf h32; omega
      · have h32 : maskBit (M 3) 2 = true := by rw [h3]; decide
        have hd32 := deg_eq_one_of_mask hf h32; omega
      · have h23 : maskBit (M 2) 3 = true := by rw [h2]; decide
        have hd23 := deg_eq_one_of_mask hf h23
        apply clique_neighborhood_deg_le_two f (3, 2) (2, 1) (3, 1) (2, 2) (2, 3) (3, 3)
        · decide
        · decide
        · omega
        · decide
        · omega
        · decide
        · omega
    · rcases hM23 with ⟨_, h3⟩ | ⟨h2, h3⟩ | ⟨_, h3⟩
      · have h33 : maskBit (M 3) 3 = true := by rw [h3]; decide
        have hd33 := deg_eq_one_of_mask hf h33; omega
      · have h33 : maskBit (M 3) 3 = false := by rw [h3]; decide
        have h23 : maskBit (M 2) 3 = true := by rw [h2]; decide
        have hd23 := deg_eq_one_of_mask hf h23
        have hd33 : (Finset.univ.filter (fun q => IsNbr ((3 : Fin 4), (3 : Fin 4)) q ∧ f q = f (3, 3))).card = 0 := by
          apply zero_corner_deg_zero hf h33 (a := (2, 2)) (b := (3, 2)) (c := (2, 3))
          · decide
          · decide
          · decide
          · decide
          · omega
          · omega
        omega
      · have h33 : maskBit (M 3) 3 = true := by rw [h3]; decide
        have hd33 := deg_eq_one_of_mask hf h33; omega
  have heven := even_card_deg_one_of_le_two f hle
  have hcard :
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
        (Finset.univ.filter (fun q => IsNbr p q ∧ f q = f p)).card = 1)).card =
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => maskBit (M p.1) p.2 = true)).card := by
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eqOneMap_iff_filter_card, hf]; rfl
  rw [hcard] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-! #### Finite classification of rejecting n = 3 and n = 4 words -/

def revMaskNat (m : Nat) : Nat :=
  ((m &&& 1) <<< 3) ||| ((m &&& 2) <<< 1) ||| ((m &&& 4) >>> 1) ||| ((m &&& 8) >>> 3)

lemma revMask_val (m : Fin 16) : (revMask m).val = revMaskNat m.val := by
  fin_cases m <;> decide

def isForb3Nat (m0 m1 m2 : Nat) : Bool :=
  ((rowPopNat m0 + rowPopNat m1 + rowPopNat m2) % 2 == 1) &&
  m1.testBit 1 && m1.testBit 2 &&
  (m0.testBit 0 || m0.testBit 1 || m1.testBit 0) &&
  (m0.testBit 2 || m0.testBit 3 || m1.testBit 3) &&
  (m2.testBit 0 || m2.testBit 1 || m1.testBit 0) &&
  (m2.testBit 2 || m2.testBit 3 || m1.testBit 3)

def isExtra3BaseNat (m0 m1 m2 : Nat) : Bool :=
  (((rowPopNat m0 + rowPopNat m1 + rowPopNat m2) % 2 == 1) &&
    (m0 == 5 || m0 == 6 || m0 == 7) && (m1 == 10 || m1 == 11) && (m2 == 5 || m2 == 6 || m2 == 7)) ||
  (m0 == 2 && m1 == 13 && (m2 == 2 || m2 == 14))

def isExtra3OrbNat (m0 m1 m2 : Nat) : Bool :=
  isExtra3BaseNat m0 m1 m2 ||
  isExtra3BaseNat (revMaskNat m0) (revMaskNat m1) (revMaskNat m2) ||
  isExtra3BaseNat m2 m1 m0 ||
  isExtra3BaseNat (revMaskNat m2) (revMaskNat m1) (revMaskNat m0)

lemma n3_classify_raw :
    natAll (fun m0 =>
      let q1 := minTransT.g 512 m0
      natAll (fun m1 =>
        let q2 := minTransT.g 512 (q1 * 16 + m1)
        natAll (fun m2 =>
          let q3 := minTransT.g 512 (q2 * 16 + m2)
          if minAccBits.testBit q3 then true
          else isForb3Nat m0 m1 m2 || isExtra3OrbNat m0 m1 m2) 16) 16) 16 = true := by
  decide +kernel

lemma forbidden3_of_nat (M : Fin 3 → Fin 16) (h : isForb3Nat (M 0).val (M 1).val (M 2).val = true) :
    Forbidden (by omega : 3 ≤ 3) M := by
  unfold isForb3Nat at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hodd, hm11⟩, hm12⟩, htl⟩, htr⟩, hbl⟩, hbr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [total_pop_eq_sum, Fin.sum_univ_three, rowPop_eq_nat, rowPop_eq_nat, rowPop_eq_nat]
    exact Nat.odd_iff.mpr hodd
  · intro i hi1 hi2
    have hi : i = 1 := Fin.ext (by omega)
    subst hi; simp only [maskBit_eq_testBit]; exact ⟨hm11, hm12⟩
  · simp only [maskBit_eq_testBit]
    rcases htl with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · simp only [maskBit_eq_testBit]
    rcases htr with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · simp only [maskBit_eq_testBit]
    rcases hbl with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · simp only [maskBit_eq_testBit]
    rcases hbr with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)

lemma not_realizable_of_extra3Base (M : Fin 3 → Fin 16)
    (h : isExtra3BaseNat (M 0).val (M 1).val (M 2).val = true) : ¬ Realizable M := by
  unfold isExtra3BaseNat at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hodd, hm0⟩, hm1⟩, hm2⟩ | ⟨⟨h0, h1⟩, h2⟩
  · apply not_realizable_of_extraA M
    have hM0 : M 0 = 5 ∨ M 0 = 6 ∨ M 0 = 7 := by
      rcases hm0 with (a | b) | c
      · exact Or.inl (Fin.ext a)
      · exact Or.inr (Or.inl (Fin.ext b))
      · exact Or.inr (Or.inr (Fin.ext c))
    have hM1 : M 1 = 10 ∨ M 1 = 11 := by
      rcases hm1 with a | b
      · exact Or.inl (Fin.ext a)
      · exact Or.inr (Fin.ext b)
    have hM2 : M 2 = 5 ∨ M 2 = 6 ∨ M 2 = 7 := by
      rcases hm2 with (a | b) | c
      · exact Or.inl (Fin.ext a)
      · exact Or.inr (Or.inl (Fin.ext b))
      · exact Or.inr (Or.inr (Fin.ext c))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [total_pop_eq_sum, Fin.sum_univ_three, rowPop_eq_nat, rowPop_eq_nat, rowPop_eq_nat]
      exact Nat.odd_iff.mpr hodd
    · rcases hM0 with h | h | h <;> (rw [h]; decide)
    · rcases hM0 with h | h | h <;> (rw [h]; decide)
    · rcases hM0 with h | h | h <;> (rw [h]; decide)
    · rcases hM1 with h | h <;> (rw [h]; decide)
    · rcases hM1 with h | h <;> (rw [h]; decide)
    · rcases hM1 with h | h <;> (rw [h]; decide)
    · rcases hM2 with h | h | h <;> (rw [h]; decide)
    · rcases hM2 with h | h | h <;> (rw [h]; decide)
    · rcases hM2 with h | h | h <;> (rw [h]; decide)
  · apply not_realizable_of_extraB3 M
    refine ⟨Fin.ext h0, Fin.ext h1, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (Fin.ext h2)
    · exact Or.inr (Fin.ext h2)

lemma upper_bound_n3 (M : Fin 3 → Fin 16) (hR : Realizable M) : dfaAccepts M := by
  by_contra hrej
  have hacc : minAcc (dfaRunAux 3 M) = false := by
    unfold dfaAccepts at hrej; cases h : minAcc (dfaRunAux 3 M) <;> simp_all
  have hc := natAll_spec _ 16 (natAll_spec _ 16 (natAll_spec _ 16 n3_classify_raw
    (M 0).val (M 0).isLt) (M 1).val (M 1).isLt) (M 2).val (M 2).isLt
  have hq3 : minAccBits.testBit (minTransT.g 512 (minTransT.g 512 (minTransT.g 512 (M 0).val * 16 + (M 1).val) * 16 + (M 2).val)) = false := by
    simpa [dfaRunAux, minAcc, minTrans] using hacc
  simp only [hq3, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hc
  rcases hc with hforb | horb
  · exact not_realizable_of_forbidden (by omega) M (forbidden3_of_nat M hforb) hR
  · unfold isExtra3OrbNat at horb
    simp only [Bool.or_eq_true] at horb
    rcases horb with ((h1 | h2) | h3) | h4
    · exact not_realizable_of_extra3Base M h1 hR
    · have hRh := Realizable.hflip hR
      apply not_realizable_of_extra3Base (fun i => revMask (M i)) _ hRh
      simpa [revMask_val] using h2
    · have hRv := Realizable.vflip hR
      apply not_realizable_of_extra3Base (fun i : Fin 3 => M ⟨3 - 1 - i.val, by omega⟩) _ hRv
      simpa using h3
    · have hRhv := Realizable.vflip (Realizable.hflip hR)
      apply not_realizable_of_extra3Base (fun i : Fin 3 => revMask (M ⟨3 - 1 - i.val, by omega⟩)) _ hRhv
      simpa [revMask_val] using h4

def isForb4Nat (m0 m1 m2 m3 : Nat) : Bool :=
  ((rowPopNat m0 + rowPopNat m1 + rowPopNat m2 + rowPopNat m3) % 2 == 1) &&
  m1.testBit 1 && m1.testBit 2 && m2.testBit 1 && m2.testBit 2 &&
  (m0.testBit 0 || m0.testBit 1 || m1.testBit 0) &&
  (m0.testBit 2 || m0.testBit 3 || m1.testBit 3) &&
  (m3.testBit 0 || m3.testBit 1 || m2.testBit 0) &&
  (m3.testBit 2 || m3.testBit 3 || m2.testBit 3)

def isExtra4BaseNat (m0 m1 m2 m3 : Nat) : Bool :=
  m0 == 2 && m1 == 13 &&
  ((m2 == 6 && m3 == 14) || (m2 == 14 && m3 == 6) || (m2 == 14 && m3 == 10))

def isExtra4OrbNat (m0 m1 m2 m3 : Nat) : Bool :=
  isExtra4BaseNat m0 m1 m2 m3 ||
  isExtra4BaseNat (revMaskNat m0) (revMaskNat m1) (revMaskNat m2) (revMaskNat m3) ||
  isExtra4BaseNat m3 m2 m1 m0 ||
  isExtra4BaseNat (revMaskNat m3) (revMaskNat m2) (revMaskNat m1) (revMaskNat m0)

lemma n4_classify_raw :
    natAll (fun m0 =>
      let q1 := minTransT.g 512 m0
      natAll (fun m1 =>
        let q2 := minTransT.g 512 (q1 * 16 + m1)
        if q2 == 16 then true else
        natAll (fun m2 =>
          let q3 := minTransT.g 512 (q2 * 16 + m2)
          if q3 == 16 then true else
          natAll (fun m3 =>
            let q4 := minTransT.g 512 (q3 * 16 + m3)
            if minAccBits.testBit q4 then true
            else isForb4Nat m0 m1 m2 m3 || isExtra4OrbNat m0 m1 m2 m3) 16) 16) 16) 16 = true := by
  decide +kernel

lemma forbidden4_of_nat (M : Fin 4 → Fin 16) (h : isForb4Nat (M 0).val (M 1).val (M 2).val (M 3).val = true) :
    Forbidden (by omega : 3 ≤ 4) M := by
  unfold isForb4Nat at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hodd, hm11⟩, hm12⟩, hm21⟩, hm22⟩, htl⟩, htr⟩, hbl⟩, hbr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [total_pop_eq_sum, Fin.sum_univ_four, rowPop_eq_nat, rowPop_eq_nat, rowPop_eq_nat, rowPop_eq_nat]
    exact Nat.odd_iff.mpr hodd
  · intro i hi1 hi2
    have hic : i = 1 ∨ i = 2 := by
      by_cases h1 : i.val = 1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (by omega))
    simp only [maskBit_eq_testBit]
    rcases hic with rfl | rfl
    · exact ⟨hm11, hm12⟩
    · exact ⟨hm21, hm22⟩
  · simp only [maskBit_eq_testBit]
    rcases htl with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · simp only [maskBit_eq_testBit]
    rcases htr with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · simp only [maskBit_eq_testBit]
    rcases hbl with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  · simp only [maskBit_eq_testBit]
    rcases hbr with (a | b) | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)

lemma not_realizable_of_extra4Base (M : Fin 4 → Fin 16)
    (h : isExtra4BaseNat (M 0).val (M 1).val (M 2).val (M 3).val = true) : ¬ Realizable M := by
  unfold isExtra4BaseNat at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h0, h1⟩, h23⟩
  apply not_realizable_of_extraB4 M
  refine ⟨Fin.ext h0, Fin.ext h1, ?_⟩
  rcases h23 with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
  · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
  · exact Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext a, Fin.ext b⟩)

lemma upper_bound_n4 (M : Fin 4 → Fin 16) (hR : Realizable M) : dfaAccepts M := by
  by_contra hrej
  have hacc : minAcc (dfaRunAux 4 M) = false := by
    unfold dfaAccepts at hrej; cases h : minAcc (dfaRunAux 4 M) <;> simp_all
  let q1 := minTrans 0 (M 0)
  let q2 := minTrans q1 (M 1)
  let q3 := minTrans q2 (M 2)
  let q4 := minTrans q3 (M 3)
  have hq4_eq : dfaRunAux 4 M = q4 := rfl
  rw [hq4_eq] at hacc
  have hq3_ne : q3 ≠ ⟨16, by omega⟩ := by
    intro h; rw [show q4 = minTrans q3 (M 3) from rfl, h, minTrans_sink, minAcc_sink] at hacc
    exact Bool.noConfusion hacc
  have hq2_ne : q2 ≠ ⟨16, by omega⟩ := by
    intro h
    apply hq3_ne
    rw [show q3 = minTrans q2 (M 2) from rfl, h, minTrans_sink]
  have h1 := natAll_spec _ 16 (natAll_spec _ 16 n4_classify_raw (M 0).val (M 0).isLt) (M 1).val (M 1).isLt
  have hq2v : (minTransT.g 512 (minTransT.g 512 (M 0).val * 16 + (M 1).val) == 16) = false :=
    beq_false_of_ne (fun he => hq2_ne (Fin.ext (by simpa [q2, q1, minTrans] using he)))
  simp only [hq2v, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := natAll_spec _ 16 h1 (M 2).val (M 2).isLt
  have hq3v : (minTransT.g 512 (minTransT.g 512 (minTransT.g 512 (M 0).val * 16 + (M 1).val) * 16 + (M 2).val) == 16) = false :=
    beq_false_of_ne (fun he => hq3_ne (Fin.ext (by simpa [q3, q2, q1, minTrans] using he)))
  simp only [hq3v, Bool.false_eq_true, ↓reduceIte] at h2
  have hc := natAll_spec _ 16 h2 (M 3).val (M 3).isLt
  have hq4v : minAccBits.testBit (minTransT.g 512 (minTransT.g 512 (minTransT.g 512 (minTransT.g 512 (M 0).val * 16 + (M 1).val) * 16 + (M 2).val) * 16 + (M 3).val)) = false := by
    simpa [q4, q3, q2, q1, minAcc, minTrans] using hacc
  simp only [hq4v, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hc
  rcases hc with hforb | horb
  · exact not_realizable_of_forbidden (by omega) M (forbidden4_of_nat M hforb) hR
  · unfold isExtra4OrbNat at horb
    simp only [Bool.or_eq_true] at horb
    rcases horb with ((h1 | h2) | h3) | h4
    · exact not_realizable_of_extra4Base M h1 hR
    · have hRh := Realizable.hflip hR
      apply not_realizable_of_extra4Base (fun i => revMask (M i)) _ hRh
      simpa [revMask_val] using h2
    · have hRv := Realizable.vflip hR
      apply not_realizable_of_extra4Base (fun i : Fin 4 => M ⟨4 - 1 - i.val, by omega⟩) _ hRv
      simpa using h3
    · have hRhv := Realizable.vflip (Realizable.hflip hR)
      apply not_realizable_of_extra4Base (fun i : Fin 4 => revMask (M ⟨4 - 1 - i.val, by omega⟩)) _ hRhv
      simpa [revMask_val] using h4

theorem upper_bound {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin 16) (hR : Realizable M) :
    dfaAccepts M := by
  match n with
  | 0 => omega
  | 1 => exact upper_bound_n1 M hR
  | 2 => exact upper_bound_n2 M hR
  | 3 => exact upper_bound_n3 M hR
  | 4 => exact upper_bound_n4 M hR
  | k + 5 =>
    by_contra hrej
    exact not_realizable_of_forbidden (by omega) M (dfa_reject_imp_forbidden_ge_5 (by omega) M hrej) hR

/-! ### Part 3: Compact Sound Lower-Bound Certificates (L_even + L_odd) for ALL n ≥ 1 -/

def eSubT : T := T.N (T.N (T.N (T.N (T.L 0x151913c9aaca3f14c802b1103c08000d) (T.L 0x54644d5651f8802b1103c08000b)) (T.N (T.L 0x154a94e25124843a1c0ce421087a39170b03c0511) (T.L 0x2cb5aaa4e248fa79b81bcd667211027f198b8580512))) (T.N (T.N (T.L 0xad55a71247d381bcd667211027f198b8580510) (T.L 0xaa54a7128923819cae4220484391b8b8580510)) (T.N (T.L 0x17cb3d6aa52c943d5d0e06d3599c863f8b8580511) (T.L 0x2b5549c431f4e06f361acce4da110233170b03a0512)))) (T.N (T.N (T.N (T.L 0xc3d72b528923cdacce66211027f198b8220510) (T.L 0x2b5529c4a1d0e06d3599c843f8b858050e)) (T.N (T.L 0xad4e248fa70379b0d667211027f198b8580510) (T.L 0x56a712892381acce66211027f170b00e050f))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))
def eTransT : T := T.N (T.N (T.N (T.N (T.L 0x15b1b11a81141291) (T.L 0x15b1b11781131261)) (T.N (T.L 0xb11515b118716115) (T.L 0xb11a19b118814118))) (T.N (T.N (T.L 0xb11b1bb118818119) (T.L 0xb11b1bb118818119)) (T.N (T.L 0xb11b1bb118818119) (T.L 0xb11b1bb118818119)))) (T.N (T.N (T.N (T.L 0xb11b1bb118818119) (T.L 0xb11b1bb118818119)) (T.N (T.L 0xb11b1bb118818119) (T.L 0xb11b1bb118818119))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))
def eWitT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x38bce2df87ab19ec7ae19e87af1ae86bf1aa86) (T.L 0xac18244b818c8bd41ef06c22ca41a819cca26072842504a81)) (T.N (T.L 0x29c65b1ee46761f787791fa4abd1aa46b71a9869031c09da1d289101dfc9) (T.L 0x2b42b90af42a908ec4ae08e84af0ae82bf0aa82))) (T.N (T.N (T.L 0x9242cacd262c6cb2cf494210ac6fd25eca6e28b867a2a3c62f18a86) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0xd82ab09f824c899b09b426b0bf090226dc29d09b82b50a7c29a09a82)))) (T.N (T.N (T.N (T.L 0x922248ce2b2cc29210816b1dac6a920ecc6e1db863a31bc76f19a86) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c88b20ac8ab20b88ae20bc80a222882a22a88) (T.L 0x2b08b8208c8ed12f08290aa0802209832e10b822f10bc22a10a82))) (T.N (T.N (T.L 0x38cce31ac5ab15b85ae15bc5af16e856a16a85) (T.L 0x2b05b814c8c9b05a056b06a050231ccc9d05b819f05bc19505a81)) (T.N (T.L 0xa7156c5b9159c59b16f45a916f89b714b89a616c091a2e7c58f26fc9) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83))))) (T.N (T.N (T.N (T.N (T.L 0x389ce25f86fe19ec6fb19e86fa1b3c97f1bfc6) (T.L 0x1e062707e06091118432272c4d419f06c224a41fc1acca26072842504a81)) (T.N (T.L 0x3d865b1b349761b7867918a493d27f463727dc69029c08da192881019fc8) (T.L 0x2b42b90af42a908ec4ae08e84af0ae82bf0aa82))) (T.N (T.N (T.L 0xa4102480b27348ce1b2c98e24f484210f86fd20ec92e24ec63a252863a18fc6) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0xe126b08f820c889b09b426b0bf080222dc29d09b82b50a7c29a09a82)))) (T.N (T.N (T.N (T.L 0x91c2ca891db48cb28a474205ac67e26a471928eca6e18e8a6f193c92012fc6) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87) (T.L 0x2b07b81c8c7ed12f07290aa07021c9832e10b822f10bc22a10a82))) (T.N (T.N (T.L 0x38ace29ac5ab15b85ae15bc5af16e856a16a85) (T.L 0x2b05b814c8a9b05a056b06a050229cca9d05b819f05bc19505a81)) (T.N (T.L 0xa7156c5b9159c59b16f45a916f88b714b88a616c081a267c58f22fc8) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xf6156c7cd35d87ed11f0bfd1ef843714b84f7158008504bc47a16fc4) (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca)) (T.N (T.L 0x38dce35f87fe1dec7fb1de87fa1f3cd7f1ffc7) (T.L 0x1e074b27e075e2d9c2762f6c3e92df07c236f42fc1ecd07b0cbc27a0efc2))) (T.N (T.N (T.L 0x3e45ce30f45fd14ec5fb14e85fa173cc3f17fc5) (T.L 0x927c8ccd24607cb38f49972e5c06b03f49c41decb9d01e8b9f01bc0652da80)) (T.N (T.L 0xd82eb09f824c89ce1e38d3e1ff090224dcc2e34ec73a35287cf1cfc7) (T.L 0x3e43ce24f43fd0cec3fb0ce83fa0f3c93f0ffc3)))) (T.N (T.N (T.N (T.L 0x3e44ce3cf44fd10ec4fb10e84fa133cf3f13fc4) (T.L 0x2488920c8fcd08a482902a48023dccf2e28980ca089402a28a80)) (T.N (T.L 0xa32178fb8208c8de3ef08a822f87b321b87a221c0d1a31bc74f36fc7) (T.L 0x3e428b20f42fd08ec2fb08e82fa0a2883f0bfc2))) (T.N (T.N (T.L 0xf6116c6b9199c6de12f46a919f443710644f711c021a346847a11fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x390ce41ac6ab19b86ae19bc6af1ae866a1aa86) (T.L 0x2b06b818c90de09a067e0aa060240dc21909ec21a09e822a0dfc2))))) (T.N (T.N (T.N (T.N (T.L 0xd844246f919d86ce163893e17f46010cecd6e10ec53a35bc4ef12fc4) (T.L 0x3e43ce38f43fd0cec3fb0ce83fa0f3ce3f0ffc3)) (T.N (T.L 0x391ce45f86fe19ec6fb19e86fa1b3d17f1bfc6) (T.L 0xf81a9c2cd3bb41c739f069706f41fc18dc22e05ec23508bc17a0afc1))) (T.N (T.N (T.L 0x38dce35f85fe15ec5fb15e85fa173cd7f17fc5) (T.L 0xe122b05f814c8d9b01b406b03f050234dc39d01b80350e7c09a01a80)) (T.N (T.L 0xc92eb45f915d85de163883e1bf450229ecc2e20ec67a33685df14fc6) (T.L 0x3e42ce28f42fd08ec2fb08e82fa0b3ca3f0bfc2)))) (T.N (T.N (T.N (T.L 0x2c9ce25f84fe11ec4fb11e84fa133c97f13fc4) (T.L 0x3e04891cc89cd05f042903f040225ccb2e0c980ca049402a0ca80)) (T.N (T.L 0xf9116c4b81dd84e92ef07831df88fd12cc77b236844a22fc6) (T.L 0x3e418b1cf41fd04ec1fb04e81fa062873f07fc1))) (T.N (T.N (T.L 0x923348ce131cf3d210816b14f84fd21ecb6e14ec47a2d2843a10fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x3e08cd40c88de05f0f7e07f080220dc11905ec11a05e812a09fc1))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xf9196c6cd39d86941cf4ec234f85fd18ecc3b15bc43a16fc4) (T.L 0x3e43ce34f43fd0cec3fb0ce83fa0f3cd3f0ffc3)) (T.N (T.L 0x38ece39f86fe19ec6fb19e86fa1b3ce7f1bfc6) (T.L 0xe412b06f818c8eed05e42bd07f060238dc22e05ec23508bc1ef06fc1))) (T.N (T.N (T.L 0x38cce31f85fe15ec5fb15e85fa173cc7f17fc5) (T.L 0xe122b05f814c8c9b01b406b03f050230dc39d01b80350e7c09a01a80)) (T.N (T.L 0xe136b45f915d85de163883e1bf450229ecb2e20ec67a2f685df14fc6) (T.L 0x3e42ce28f42fd08ec2fb08e82fa0b3ca3f0bfc2)))) (T.N (T.N (T.N (T.L 0x2c9ce25f84fe11ec4fb11e84fa133c97f13fc4) (T.L 0x3e04891cc89cd05f042903f040224ecf2e0c980ca049402a0ca80)) (T.N (T.L 0x3e44b81dd84de12f077e23f44021ecc76e19ec8da112886a1afc6) (T.L 0x3e418b1cf41fd04ec1fb04e81fa062873f07fc1))) (T.N (T.N (T.L 0x248cd20c8fce10f483e13f48023dccf6e14ec44a10e846a14fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x3e08cd3cc88de04f4f7e07f080220dc11905ec11a05e812a09fc1))))) (T.N (T.N (T.N (T.N (T.L 0xf91d6c7cd31d879424f4cc236f44fd1cecb3b18bc43a1afc4) (T.L 0x3e43ce34f43fd0cec3fb0ce83fa0f3cd3f0ffc3)) (T.N (T.L 0x38cce31f87fe1dec7fb1de87fa1f3cc7f1ffc7) (T.L 0xe12eb07f81cc8ced05e42bd07f070230dc22e05ec23508bc1ef06fc1))) (T.N (T.N (T.L 0x38bce2df86fe19ec6fb19e86fa1b3cb7f1bfc6) (T.L 0xe132b06f818c8b9b01b406b03f06022cecd9d01b803a367c09a01a80)) (T.N (T.L 0xe136b46f919d86de1a38c3e1ff460228dcb2e30ec73a33686df18fc7) (T.L 0x3e42ce28f42fd08ec2fb08e82fa0b3ca3f0bfc2)))) (T.N (T.N (T.N (T.L 0x3e44ce38f44fd10ec4fb10e84fa133ce3f13fc4) (T.L 0x2498924c8ecd04a492902a490239cce2e0c980ca049402a0ca80)) (T.N (T.L 0x2b09b8248c9de3af096b22a090226cc96e1db886f1dbc86a1efc7) (T.L 0x3e418b24f41fd04ec1fb04e81fa062893f07fc1))) (T.N (T.N (T.L 0x2b45b9159c5de12f457e12a455614dc41911ec41a11e846a19fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x38fce3dac5ab15b85ae15bc5af16e856a16a85) (T.L 0x2b05b814c8fde05a057e06a05023cdc11905ec11a05e812a09fc1)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xf9116c4cd2dd849414f4bc225f87fd11eca7b1dbc34a1efc3) (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9)) (T.N (T.L 0x38bce2df84fe11ec4fb11e84fa133cb7f13fc4) (T.L 0xe40eb04f810c8bed05e42bd07f04022cdc22e05ec23508bc1ef06fc1))) (T.N (T.N (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7) (T.L 0xe11ab07f81cc879b01b406b03f07021dcca9d01b804a427c09a01a80)) (T.N (T.L 0x393eb08f820c88ce123863e13f080220ecb2e18ec43a2d284cf10fc4) (T.L 0x3e42ce20f42fd08ec2fb08e82fa0b3c83f0bfc2)))) (T.N (T.N (T.N (T.L 0x38dce35f83fe0dec3fb0de83fa0f3cd7f0ffc3) (T.L 0x3e038914c8dcd05f032903f030235ccd2e24980ca049402a24a80)) (T.N (T.L 0x3e43b815d83de0ef057e1bf430216cc52e31ec6da0d2862a31fc6) (T.L 0x3e418b14f41fd04ec1fb04e81fa062853f07fc1))) (T.N (T.N (T.L 0x246cd18c8ece0cf463e0ff460238dcc2e1cec34a0ce832a1cfc3) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c6ce18f86fe18ec6fb18e860a1b3c63f1bfc6) (T.L 0x3e06cd38c86de04f4e7e07f060218dc11905ec11a05e812a09fc1))))) (T.N (T.N (T.N (T.N (T.L 0xf9196c6cd29d86c11cf4ac23dac1fd1adc16e067c16f05a81) (T.L 0x3e44ce3cf44fd10ec4fb10e84fa133cf3f13fc4)) (T.N (T.L 0x2cace29f86fe19ec6fb19e86fa1b3ca7f1bfc6) (T.L 0xc93ab06f818c8aed09e43bd0bf060228dc32e09ec3350cbc2ef0afc2))) (T.N (T.N (T.L 0x2b41b906f41a905ec5ae05e85af06e81bf06a81) (T.L 0xe126b05f815d879b01b406b03f05561cdc49d01b8035127c09a01a80)) (T.N (T.L 0xe13eb45f915d85de163893e1bf450231ecd2e24ec67a37685df14fc6) (T.L 0x3e43ce30f43fd0cec3fb0ce83fa0f3cc3f0ffc3)))) (T.N (T.N (T.N (T.L 0x2cbce2cf8bfe2cecbfb2ce8b0a2f3cb3f2ffcb) (T.L 0x2488920c8bcd08a482902a48022dece2e10980ca089402a10a80)) (T.N (T.L 0x2b08b8208c8ce36f087e26a080222cc86e19ec96f192896a1afc6) (T.L 0x3e428b20f42fd08ec2fb08e82fa0a2883f0bfc2))) (T.N (T.N (T.L 0x249cd25190de40f492907f495641cce6e14b816f14bc16a14a81) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x3e09cd44c89de09f107e0bf090224dc21909ec21a09e822a0dfc2)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xf9196c6cd31d869420f4c4238f85fd18ecb3b15bc43a16fc4) (T.L 0x3e43ce38f43fd0cec3fb0ce83fa0f3ce3f0ffc3)) (T.N (T.L 0x38cce31f86fe19ec6fb19e86fa1b3cc7f1bfc6) (T.L 0xe412b06f818c8c9b05b416b07f060232dc19d05b81b5067c19a05a81))) (T.N (T.N (T.L 0x38bce2df85fe15ec5fb15e85fa173cb7f17fc5) (T.L 0xe126b05f814c8b9b01b406b03f05022cdc39d01b80350e7c09a01a80)) (T.N (T.L 0xc92ab45f915d85de163893e1bf45023cdcb2e24ec63a33685df14fc6) (T.L 0x2b41b906f41a904ec2ae04e82af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2c78b1df84fe11ec4fb11e84fa122877f13fc4) (T.L 0x3e04b81c8c7ed0df042903f04021ecc72e0c9802f0c9402a0ca80)) (T.N (T.L 0x3e44b821d84de12f087e27f440222cc86e19ec9da112896a1afc6) (T.L 0x2c88b20ac8ab20b88ae20bc80a222882a22a88))) (T.N (T.N (T.L 0x249cd24c8dce10f493e13f490235eca6e14ec44a10e846a14fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x3e09cd34c89ed08f4d2907f090224dcd2e08b812f08bc12a08a81))))) (T.N (T.N (T.N (T.N (T.L 0xf9116c4cd29d849414f4ac225f87fd10dca7b1dbc34a1efc3) (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9)) (T.N (T.L 0x38ace29f84fe11ec4fb11e84fa133ca7f13fc4) (T.L 0xe40eb04f810c8aed05e42bd07f040228dc22e05ec23508bc1ef06fc1))) (T.N (T.N (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7) (T.L 0xe11ab07f81cc879b01b406b03f07021cecb9d01b803a2e7c09a01a80)) (T.N (T.L 0xe12eb08f820c88ce123863e13f080220eca2e18ec43a29284cf10fc4) (T.L 0x3e42ce20f42fd08ec2fb08e82fa0b3c83f0bfc2)))) (T.N (T.N (T.N (T.L 0x38cce31f83fe0dec3fb0de83fa0f3cc7f0ffc3) (T.L 0x3e038914c8ccd05f032903f030231ccc2e24980ca049402a24a80)) (T.N (T.L 0x3e43b815d83de0ef057e1bf430216cc56e11ec6da0d2866a12fc4) (T.L 0x3e418b14f41fd04ec1fb04e81fa062853f07fc1))) (T.N (T.N (T.L 0x246cd18c8dce0cf463e0ff460235ccd2e1cec34a0ce832a1cfc3) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c6ce18f86fe18ec6fb18e860a1b3c63f1bfc6) (T.L 0x3e06cd34c86de04f4d7e07f060218dc11905ec11a05e812a09fc1)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xf9196c6cd25d86941cf49c238f85fd18ecd3b15bc43a16fc4) (T.L 0x3e43ce38f43fd0cec3fb0ce83fa0f3ce3f0ffc3)) (T.N (T.L 0x2c9ce25f86fe19ec6fb19e86fa1b3c97f1bfc6) (T.L 0xe412b06f818c89ed05e42bd07f060224dc22e05ec23508bc1ef06fc1))) (T.N (T.N (T.L 0x38dce35f85fe15ec5fb15e85fa173cd7f17fc5) (T.L 0xe122b05f814c8d9b01b406b03f050234dc39d01b80350e7c09a01a80)) (T.N (T.L 0xe13ab45f915d85de163883e1bf45022decc2e20ec67a33685df14fc6) (T.L 0x3e42ce2cf42fd08ec2fb08e82fa0b3cb3f0bfc2)))) (T.N (T.N (T.N (T.L 0x2cace29f84fe11ec4fb11e84fa133ca7f13fc4) (T.L 0x3e04891cc8acd05f042903f040228ecf2e0c980ca049402a0ca80)) (T.N (T.L 0x3e44b81dd84de12f077e23f44021ecc76e19ec8da112886a1afc6) (T.L 0x3e418b1cf41fd04ec1fb04e81fa062873f07fc1))) (T.N (T.N (T.L 0x248cd20c8fce10f483e13f48023dccf6e14ec44a10e846a14fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x3e08cd3cc88de04f4f7e07f080220dc11905ec11a05e812a09fc1))))) (T.N (T.N (T.N (T.N (T.L 0xf9196c6cd31d869420f4cc234f85fd18ecb3b15bc43a16fc4) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x38cce31f86fe19ec6fb19e86fa1b3cc7f1bfc6) (T.L 0xe412b06f818c8ced09e43bd0bf060230dc32e09ec3350cbc2ef0afc2))) (T.N (T.N (T.L 0x38bce2df85fe15ec5fb15e85fa173cb7f17fc5) (T.L 0xe126b05f814c8b9b01b406b03f05022cecd9d01b803a367c09a01a80)) (T.N (T.L 0xe136b45f915d85de163893e1bf450228dcb2e24ec63a33685df14fc6) (T.L 0x3e43ce28f43fd0cec3fb0ce83fa0f3ca3f0ffc3)))) (T.N (T.N (T.N (T.L 0x2c78b1df84fe11ec4fb11e84fa122877f13fc4) (T.L 0x3e04b81c8c79b05f042903f04021ecc79d049809f049409504a80)) (T.N (T.L 0x3e44b821d84de12f087e27f440222cc86e19ec9da112896a1afc6) (T.L 0x3e428b20f42fd08ec2fb08e82fa0a2883f0bfc2))) (T.N (T.N (T.L 0x249cd24c8ece10f493e13f490239cce6e14ec44a10e846a14fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x3e09cd38c89de08f4e7e0bf090224dc21909ec21a09e822a0dfc2))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))))
def eAccT : T := T.N (T.N (T.N (T.N (T.L 0xfffc5fc803ffc907f0bffc6) (T.L 0xfffc5fc703ffc807f0bffc6)) (T.N (T.L 0xfc603f0bffc40fffc5fc72bf) (T.L 0xfc803f07ffc40bffc5fc60ff))) (T.N (T.N (T.L 0xfc803f07ffc40bffc5fc60ff) (T.L 0xfc503f07ffc40bffc6fc70ff)) (T.N (T.L 0xfc603f07ffc30bffc7fc427f) (T.L 0xfc903f0bffcb0fffc1fc613f)))) (T.N (T.N (T.N (T.L 0xfc903f23ffc407ffc5fc60ff) (T.L 0xfc603f07ffc30bffc7fc427f)) (T.N (T.L 0xfc803f07ffc40bffc5fc60ff) (T.L 0xfc903f0bffc40fffc5fc607f))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))
def eParBits : Nat := 0xffc

def oSubT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x59aa3227935594ad3f14c802b1103c08000f) (T.L 0x54644d5651f8802b1103c08000b)) (T.N (T.L 0x2dd5aaa54a712892421d0e06b339087f0f044160512) (T.L 0x5a6cb5cad55248f370379acce42204aa33170b04a0513))) (T.N (T.N (T.L 0x2d35aab552712479b81bcd6672110255198b8220512) (T.L 0xb3d6aad287aba1c0da6b33998863f8b8580510)) (T.N (T.L 0x2f35aaa4e218fa70379b0d66726d08810e8440e0512) (T.L 0x61ed35cad55a48f579b599ccc48211027f170b0220513)))) (T.N (T.N (T.N (T.L 0xb4d8a490575b79b0d6692b9288a409fc942e088400e0514) (T.L 0xb355ea331984aa451a853e1d6dd6ab4998cb6531186ba5cabd5aa54b24d14833f1dcdc662c94c9e31168ac44160a83c12072c)) (T.N (T.L 0x62ae96eb3d82b554a94f2713298cb249118742a00f870375aed0672e1649044a11007f3617c842d1208c220627) (T.L 0x182ba5c2dd67ad552a7529fcf2712c944921d08803d5c0d767b3980b844a10fe5d2c108742e1688c3c17088280c0529))) (T.N (T.N (T.L 0x3097fb8dbed95dadd56a346a14fa753495caa44fd7c3d1d0e26e36d96ca4f249228642a0cfc53248c456160983c08002a) (T.L 0xbe5e6ef6eb4d8ec554a4ce2672482c0de6eb70379acd267b395c9b4a22d08813f92c94421c0cc5c2c14094220528)) (T.N (T.L 0xc25feed71b5576af55a8cea45097ebedecf274b95b6d568b2d94b951261228a43a14fc5b299246a2f158981e0428) (T.L 0x612ff7db8dbed55daad46752b9144216fd7dbd9e4cb6521d0a7e2d94c7635178ac4c2204810040123))))) (T.N (T.N (T.N (T.N (T.L 0x62af372b75a6c15ead56283389245a2711864220afe7d3cdc0da6b33d9ccd6626d3290421fcc84217094220527) (T.L 0xbe5e6d367b152671339248e0b037cbb9d6e06c359a4ce5aab9549b4b2511a8b421fc7033190b8582812844100528)) (T.N (T.L 0x62b097fbb5c6df6db65aac155a14ea732b9349645178b45202fd7cbe1e4e872b85bcdd6cb29449848a290e853f1c4b653260d4643115888280f33) (T.L 0x612e36fb65aabb55a14ea732f95c9a4b228842e12fd7dbe1e4e971b6594bb43a14fc5b298ec6a31178ac4c190902408022b))) (T.N (T.N (T.L 0x30f80bcdd2e569b3d82bd5aac5528b419fce2512491c5a270e864220b007f3a1cce470379b4d86b3399890421fcb8331604410072e) (T.L 0x5feed71b7d9aaf51a5d2a75399a4c24b2283409faee7638dc2de6cb2962a54f2712e8a43a15047e2993c6a2b1104808002b)) (T.N (T.L 0x187be5e6e972b75a6b554a9506712491c4e190581c01fcf979b99c8e06f369b0d06728d329044210fe421b8d8642c088400e052d) (T.L 0x187c2dd2db69ad5527738964a2492389c461908803f9f2f579b91c0d86b339087f2e0f06e36190b8582308830140529)))) (T.N (T.N (T.N (T.L 0x6331789c1deef571b7d9abb55a8d0a753995c9645188bc56290b83c1a02fd72b85badb6cb29769c4c2450e853f16ca635158481e042f) (T.L 0x6170971b55a6bb55a9506712e9649626fd7b3cdbada42a1104411c0d4682f1609024081f)) (T.N (T.L 0x187c05fef36eae55aa93b95c9a271084c15c8e16f3755a984a22d1085421acb8331d) (T.L 0x188c1ddae36cb555eab3a9cc9645178ac52210b80bf5f6f6793a1c6e16f375aaa34da4514853f1b8da59250ec7235188ac1e042d))) (T.N (T.N (T.L 0x3077fb8dbed966add56853a9ccae4b228ac5213017eb95c6e16eb6db2ca4e2612287429f8b6531d8d468311107404002a) (T.L 0x612e36fb55a6bb42a0cee712e964a6512588bf5ecf36eb69709843a150459208d4682f16090240823)) (T.N (T.L 0xb95c6df5dad54a7d3a92441fcfd7dbe5c2e06eb69a0ce4c24d0a70371707033170a03a1120) (T.L 0x5a6b554a94e2512488c31fce8703799c9421908761113)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xad552712892381b4ce66241087f231085c2c10) (T.L 0xc65dae36fb3576b95babd5aab429f4ea732b92c8a311485c260cfd72b8dc2dd6db65a0cb652ed309143a14fc5b299206a2b130481e0430)) (T.N (T.L 0x5fefb71b757ebb5baad4e752b9244e23087b385b0d66824d0a6e248e050241b) (T.L 0xc65f6ed71ae56ead55a2cea732c95c9a4b228c45217067ebc9d0e370b79badb65261228a43a14fc652e16ca64b1a8c45e2b0b8481e0430))) (T.N (T.N (T.L 0x2ff74b95bed35da8d067f3c9d4ba59249145a291388431eaf274399c2de4da6528913f164761a22) (T.L 0x632ff76b8dbecd5dae56eaf56aad0a7d3a9ccae4b228c4520cfd7b395c6d9652ed309143a15047e2d94c90431d8d05e2b1107404002f)) (T.N (T.L 0x31587bcdcad360af56ab153a94fe712491c5a270c84415fcfa79b91b4d86b335609b48210fe6d2e0d85c2c120440e052a) (T.L 0x17db8dbeb5549fcfa773a9ccae532692c91f6f571b85c08742a110238198bc50051d)))) (T.N (T.N (T.N (T.L 0xbfdbedd5cadd5aa93f9d4b2572284bedf4f67438dc2de652b53085421f8b8421d8d4622f128742e0424) (T.L 0x30979ba5a6bf5dae56aa953a950a83389a4ba532489c46210882c01e6e96eb69acce5aa6d32984a235086e2c92466082a)) (T.N (T.L 0x30f6ead55297389044ddce8703799cab4da510a843699c761a16) (T.L 0xc45f6e36fb3576b756aacea732b92c8a210b7ebd9cae370b6db2d1652ed2287429f8b653218ec6a3415874240228))) (T.N (T.N (T.L 0x30f6db0572ad549fc9226fa7ab95bc9442128843b198b8341116) (T.L 0x187ba5bad569a94f27738974b24b237b3cdc8e06eb4170b54f27128934822108813f9c0dc662c0a0341225)) (T.N (T.L 0x30f72b75a6b554a950679389749247138642200fe7cbcdd0e672381bcda6c3599c9948210fe5c1c0d86632160a0220c2a) (T.L 0x62b0f79b95bad360af56aa7529c492471689c3211057f3cdd0e470379b4d86b2c1369045a10fe6d2e0e058281207422052b))))) (T.N (T.N (T.N (T.N (T.L 0xc3df2dd5dad552a53a9c4a248fd703396ab14e210843b17044100218) (T.L 0xc3d6eab3e9d4ae20fb72b85a09843a14d4491c0cc500c14)) (T.N (T.L 0x30979ba5a6bf5dae56aa952a0ce25d299244e23108441600f374b75b4d66726d32984a210fe6e2c92484411c0cc50082a) (T.L 0x17fb7dbabb5cadd5aa93f9d4b2572284bf5f6fa7b38dc2de6eb6d949843a15087e2e1086a33188941e0425))) (T.N (T.N (T.L 0x5e6e972b4d82bd5aa9506712e94492471689c321105803f9f2f373381b4d667331609b4ca4116843f9706632170b022072b) (T.L 0x30f80bfdbedd5cab4fe752c95c9a451384bd9d0e16f3595a9842a10fe7e35908762c110740a0422)) (T.N (T.L 0xc3de6e972b75a6c15aac5067f3897492471689c321105803f9f2f373391b4d86b3393290421fcb8581c0cc642e1404418072c) (T.L 0x612fb76b8dbea7529d4e256fb70b79b6ce66ae5268a43a1508821a0bc5c241b)))) (T.N (T.N (T.N (T.L 0x5fed15fad552a73a95c92230b843edece16eb6db2d748a15087f2c8d45a081b) (T.L 0xbb5c6df6ab4d76af56aad0a75249145221097abc9d0e16f26d288a439f8da592510c762e1588c220f24)) (T.N (T.L 0x189c260eff71b559ab95bab556853a9cc9645158a405fafb72b8dc2db6cb55a2ca56a71309143a14fc53218ec6a341107404002d) (T.L 0xc3df2f372b4d9ec15ead562a7419fce25d289248e2d138641600fe7cb99b4d666ac13690421fcb837190b0481128))) (T.N (T.N (T.L 0x187ae552873f9549a28f36f37108813f9ac8433170b0440515) (T.L 0x30f79b95bad360af56ab153a0ce249238b44e190882c01fcf979ba1cce470369b0d648210fe5c1c0dc642c140903a112a)) (T.N (T.L 0x61f0980b7572ad54a14fe592b94c9a22fd74395bcdb6b261288542204fe7e35970aa2f170b0220523) (T.L 0xbfdcab956a8cfe752b9246216fe7dbc9d0e270b79b8d64a2290c7f3f1acb249170b02c0520))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x171ad552a7529d4e257299244617087ebcdc2e06db593285421b882331789022081d) (T.L 0x5c6dd6ab4d76b7559f4ee753895c92471489c46210c843d9e6e06eb4138984a24cfe662c124501a23)) (T.N (T.L 0x56aa93b9c4a249207f3a1c0de672b156a34a2345c1113) (T.L 0xc25f6d95daa5067f3e9dcea51259248a23087f3a1ccd967331949c4da1cb0421d8e05c1120))) (T.N (T.N (T.L 0xc2dfee569ae56ead549d49649228a425ece970b59aaca48a1508813f9a88433170b0220520) (T.L 0x187c2dcadd69ad552a752a0cf2712491c4e1908803f9f2f374399c8e06f369b0d648210fe5c1c0d86632160a0481129)) (T.N (T.L 0x176b8dbed569b3576af55a14ea49228a441ecf5793a1c6e16f375369448a1cfc6d33964943b1588c220f25) (T.L 0xbfdcadf6ab4d76b556a0cea712491451fcfd793a1c2de6726d28913f19cb2431d8e45c1120)))) (T.N (T.N (T.N (T.L 0xc3e12e36fb55a6bf5aaa54e85419c4d25d299244dfaf36eb69ac994c2411a8542208dc591a8bc2a0824) (T.L 0x187bedcae36eb556aab3a9cc9627087f3f5c6e16ea7126662c1508e38178a03a121d)) (T.N (T.L 0x5767538964ae5325883edf0e370b759cbb49a1d0a841e0e05e0017) (T.L 0xb3576a33a95c4216fb71b85aaca5da14702b14030080014))) (T.N (T.N (T.L 0x3137cb7d6aad559d4e6712b92c8a311488419fae1703659cca43a1490431d8d4683111074040022) (T.L 0x180bcdcac153a94f2772e964922d138440dd0e06d359aaca56a65208b421fcfc6b200b856220883c080025)) (T.N (T.L 0x61ebf5da9cea572992c41f6e16eb29308742900080013) (T.L 0x2ff7dbcdd2e56eb0562a93b9d4e6712e9248e270882c01fce370b81b4d867210fe5c2c108703314044180526))))) (T.N (T.N (T.N (T.N (T.L 0x17fb8dbed55babd56853a9ccae4d258c42604f274b85b0d66aab9309145215027f3f1a8b255170b056110803c0e0529) (T.L 0x166aed52a33a9c4ae532285bedc2db6ab396a984a2290e851983c080019)) (T.N (T.L 0xb155eab499d4e65719883edd6e971b852685330e05e2814) (T.L 0x6331388b3d9aad559f496311487bf5cad66ab459498451fcfc53218ec5826110740a021f))) (T.N (T.N (T.L 0x18ac3df6f979ba5cadf6eb3d7ab154a9d4a833b9744e230c82c01fcf370b81b6da6c335229042a04c85c1b8d8642429) (T.L 0x61eb5519dce25d2491c8a230e86421fce870359aaca56a4116843f9acb0401c0dc642c1103c080023)) (T.N (T.L 0x171b356aa93a9cce2512692bd9c6e170369b2ce66329709c4c245148742990b046210d4620821) (T.L 0x30f7fb7572ad549fcea592b9349627097ebd9d0e16f375ac9843a15087f3f1acb835178b00a0422)))) (T.N (T.N (T.N (T.L 0x2ab519d4e25722883edece370b759c9643a15082f160a0080016) (T.L 0x2b5549c4a24911843e5c0ce421087637170a4220512)) (T.N (T.L 0x17fb95c6df6ab4d9abb5a9d4e249228a3f9faf6793a1c2e06f3759c9b4a2450e7e3396476391c0b8220f25) (T.L 0x30f6fae56aa942a0cea512288421fce670b3998ca5c2612690429f8b043210ec5e1d1e))) (T.N (T.N (T.L 0xa4d0a752b92c6620fb7b38dc2dd6ab292685178b0140014) (T.L 0x612d35aaa54a853895ca6512691bf5cace4c21508813f154842f170440e051b)) (T.N (T.L 0xc3e0ee96faed52833c9d4a24b2288c4210fe7338d9ccc652e138984821d0a7e2c108761d20) (T.L 0x61eff72ab546773a95c9a47138842dfcfb79bc9c8e1409f8b255218e45c220e8440e051f)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3197ab8da6b554a9cea732b92c92230870365accd4821d0a823f9acac351a0bc48121e) (T.L 0xb4d6aa9539dcea572488c21ecf374385c0db6cb5962914821d0a7f35960703516090240820)) (T.N (T.L 0xc4602ff72ab546853b9d4ae4d2389c2de6f2723855c9845a1d027e2c954862e0883c0e0520) (T.L 0x2cd539d4ae16fb7b385b6d566b290a4915890080012))) (T.N (T.N (T.L 0x622df6eb4d76b554a0cea51259248a22e370b759ccc65271368740990b046210cc22041f) (T.L 0x2e355a8cea712b91441f6f670b39288742a08822f16090080016)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))
def oTransT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x305cb15284c911203c70d182c509) (T.L 0x36500140040860e040830208281)) (T.N (T.L 0x40040d90365001021c3010a040d9) (T.L 0x40040880281001021c3810804087))) (T.N (T.N (T.L 0x40040a00281001021c3810e04084) (T.L 0x40040a00281001021c3810e04082)) (T.N (T.L 0x40040a00281001021c3810e04082) (T.L 0x40040a00281001021c3810e04082)))) (T.N (T.N (T.N (T.L 0x40040a00281001021c3810e04082) (T.L 0x31298d9c0821819c816010e04082)) (T.N (T.L 0x68721b134640860e040840210201) (T.L 0x6870d81346642c0e04084021c201))) (T.N (T.N (T.L 0x30d8f2a3a68d60021c2010804083) (T.L 0x6965201460515942060840280f81)) (T.N (T.L 0x30d98aa52a12274c94fd2ac040d6) (T.L 0x30b968852a16014cadc81ac04084))))) (T.N (T.N (T.N (T.N (T.L 0x68721d266c98b042bd147035ab01) (T.L 0x696520188040d942060847080301)) (T.N (T.L 0x30d80aa02d43017694fc18864084) (T.L 0x30b96883af8d0176e9c8188e1bbe))) (T.N (T.N (T.L 0x687219e7d0009a42f514770f0252) (T.L 0x30060d9816520177652017e05882)) (T.N (T.L 0x68721d289000a042f514280f1252) (T.L 0x68723018903088431568870f2201)))) (T.N (T.N (T.N (T.L 0x30da4c290d619e76963d278e0f47) (T.L 0x2810017c040d9898e5030364201)) (T.N (T.L 0x40040a00364301c7103ca0804082) (T.L 0xa13e52a9c683019b30fdc8900082))) (T.N (T.N (T.L 0x30da48880d4d01769638188e0f03) (T.L 0x28100140040d9898e5240210201)) (T.N (T.L 0x282181898c0d9092c0840210201) (T.L 0x40040d9036430102102010804082)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x40040d90364301021c2010804082) (T.L 0x30d8f2a90d521e7694fd20a04082)) (T.N (T.L 0x2c030140040d90f940840280201) (T.L 0xad56c2acad4301a94d2520f44082))) (T.N (T.N (T.L 0xa1440d9026830102c02010f44082) (T.L 0x30d8f0890d52017694f810a04082)) (T.N (T.L 0x68721d2af20f2a42f51470208281) (T.L 0x28120140072d90806c030364201)))) (T.N (T.N (T.N (T.L 0xac04088cad43016f112010804082) (T.L 0x35a1d87d540d988dd1240210201)) (T.N (T.L 0x40040d9036430102102010804082) (T.L 0x30da48890d560176ae381ac04082))) (T.N (T.N (T.L 0x40040d9036430102802010804082) (T.L 0x2c100189000d9a09e6849a68201)) (T.N (T.L 0x6872d017d00f0642f648370f0201) (T.L 0x6872181af20f5942f51030208281))))) (T.N (T.N (T.N (T.N (T.L 0x4006c590280d01021cf810807282) (T.L 0x28030140040d908040840210201)) (T.N (T.L 0x35a1817d540d988dd1030358201) (T.L 0xac040aacad43016f112520804082))) (T.N (T.N (T.L 0x687219e7d20f5942f514770d5227) (T.L 0xac040880364301c7112010804082)) (T.N (T.L 0x68721817d00f5942f510370d5201) (T.L 0x281001358e55908040840208201)))) (T.N (T.N (T.N (T.L 0x30d00140040d908040830208201) (T.L 0xa09e52a026830102c0f810804082)) (T.N (T.L 0x30da48880d4d0176963810804082) (T.L 0x687219e7d20f5942f51470208201))) (T.N (T.N (T.L 0x40040880364301021c2010804082) (T.L 0x68721817d00f5942f51030208201)) (T.N (T.L 0x40040a00364301021124d0804082) (T.L 0xa0040c30364301021c2010804082))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x35a1817c040d94196c590210201) (T.L 0x2c100141440d9a1440840268201)) (T.N (T.L 0x40040d9036430102102010804082) (T.L 0x40040d9026830102102018954082))) (T.N (T.N (T.L 0x4004088c6d434a03403810804082) (T.L 0x6872d017d00f0642f64830208201)) (T.N (T.L 0xa09e52a026830102c10018900082) (T.L 0xa12c0a0026830102c02010804082)))) (T.N (T.N (T.N (T.L 0x35900140040d9898e5240210201) (T.L 0x2c100141440d90f2c0840268201)) (T.N (T.L 0x28030134040d908040830208201) (T.L 0x28030140040d908040830208201))) (T.N (T.N (T.L 0xbac6c0802d4d01036cf810804082) (T.L 0x3421dc40040d9ac040c70208201)) (T.N (T.L 0x28030140040d908040d90208201) (T.L 0x37a1817d032d9bac728302d4201))))) (T.N (T.N (T.N (T.N (T.L 0xa0040aa02d434a0340fcd0e04083) (T.L 0x36430134040d908040830208201)) (T.N (T.L 0x36500140040d908040830208201) (T.L 0xc804088c6d4d01c17cf810804082))) (T.N (T.N (T.L 0x3921817d8e559c5851470208201) (T.L 0x3410017c040d9ac04083cad4201)) (T.N (T.L 0x40040d902d4d0103583818957282) (T.L 0xac040c30364301c7112520804082)))) (T.N (T.N (T.N (T.L 0x36500134040d908040830210201) (T.L 0x40040d9036430102102010804082)) (T.N (T.L 0xa12c0a0026830102c020188dc082) (T.L 0xac040d902d4301a21c2010804082))) (T.N (T.N (T.L 0x36430140040d908040830208201) (T.L 0x40040d9036435803643cd0804082)) (T.N (T.L 0xac040d902d4301a21c2010f54082) (T.L 0xa12808803643010364f810804082)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x34100140040d940040a00208201) (T.L 0x34100140040d9a0040830208201)) (T.N (T.L 0xa1280a003643010364fcd0804082) (T.L 0x28030140040d908040830208201))) (T.N (T.N (T.L 0x40040d9026830102102010f56682) (T.L 0x36500134040d908040830208201)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))
def oWitT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x4e3a8410e3084131122cdce309014926385bc090807e1ea020112ac7ab18a013c11a496922f8dbe1b2049d23647b304b8d7b1f304992f747bb2eec608112852f15e87af1a28dba2ee86c031a8b) (T.L 0x2d089321c8b2706908ac1bc8b0912608b8188c52319184cd118481824b059221240bc190851601507a818f0cc33130e6235ccb19009818834886f32c6800500284cf10540)) (T.N (T.L 0x234587149c536312caad1a9c65b196c7b92e245b91a6cb761f7874915e4786176c7bd19ac9a91ea46692df472636dc66e2198d771e98660276874a25687101e68bdf1d00a6a25a88) (T.L 0xb41b607d22d8c81b0e906581d48bad08846982dd07dc1c48712399c3b90b4cb9e0db438115a09422508aa912a428415209482988962206433b12ec204306833a119439a0ee82bf0aa82))) (T.N (T.N (T.L 0x392a4c263092ce4b1d601a4042ccb806e4812122c692098428e32f01bd210842b1aa01a92aa48be2f64b191d8827b2db8b2e1964c592fecbb019e8b8f18bc6a01be8b8a18a86) (T.L 0xb121b0b721f1844b12848a318184a707b0bb904b06c712c8b4912d81942f04a8332f410121581a904a06d11f20c8c32cc6622eccbb70488cbb0420cc511284b504144ba06fc1)) (T.N (T.L 0xe4c8d18b4687189c61b1fe4b5b2c2ca8919187ce29e4b491e186b62e78bcb2aacaab2398b2618eca662eec8d01f68b1a1ce8a5a2ebc8c02afc8002aa8a) (T.L 0x2c46d21e4cb36106c4a11960bac21487642ee089b09c47612c906181ce0ad31e48bb609b42bc2308a6b0aa0aa820088022a106843320ab709b82cc2a9829f0a9429a09a82)))) (T.N (T.N (T.N (T.L 0x2d264c14e2d38c58019008924844ce2f38e92058419e2ba046800a496b1dac65402a49820af87840c64d9d1a74791058813b35b866000e8d1a21bc76f194000a37bc72a2da86) (T.L 0x2d09b125b0763161c372312c18d086c1a424183b83bb07b81cc8e890a2446700908242584a922a18349063826d025068125a06421908b1605580911520d4c318857339ccc6e00448333998004261434a063c26f016804505940)) (T.N (T.L 0xe4dc62cd8b1e312c809356cd892fb47b91e6cc671e6c69b1e2c94935b476d1b9c7b61e7868e24a4be91dacaab25a47e61edc72e25987bb264051a367c69f1cbc95a3668c9a1e0092a24009) (T.L 0xe41e707931748c6328b442d0a8455836b0952169c39831907641ae092327b44b911845183470c1c2cb0992174ccd33b04bc139a0abc245828324a44290aa090226309260cb8266109432f0bbc41508a84))) (T.N (T.N (T.L 0x2348b10d2cb4b3138da10c38d9805901892224a12088438b1f38d6112c83cb2e5016804a4a29210822b1eac5be3a303193064b191acc33b38ecb2e1db85bb142034a2dbc5af162876a16a85) (T.L 0x384a6c158c7870a1c47236343ac17c8d090c84ab8166c16704e0e2c1f8c7b21e18286112426d0604abc39a05832d08d9705505a816447483130d6231ccd6e07ccd850a1444a09bc19a059419505a81)) (T.N (T.L 0x324b392c6cc1b1878dad169c5891ee4546199c59b162ca492d24c4919b45db321879e327858e28a47bd14aca2b22a45b714b8866324071a3068b1a1a7c52f216859a160088028a88) (T.L 0x3847b11f60c9c324c6931c9c42708b43a41548dad0c84b9816e0a232a6c4b90d847611860c241cb0a921a48792339c4c136f0a83220ca6b12a43282a107c43630a26109822e0c88abb0c9442f0e684ba0ca83))))) (T.N (T.N (T.N (T.N (T.L 0x389ce25f86fe19ec6fb19e86fa1b3c97f1bfc6) (T.L 0x2707e06521cc89cb135067c1b0892907f060226cca26072842504a81)) (T.N (T.L 0x3627e46f6196c6cd25d86de19e462924f497e23f463725ec8101b7c6401dfc8) (T.L 0x2b42b90af42a908ec4ae08e84af0ae82bf0aa82))) (T.N (T.N (T.L 0x12c6a412b4809202c9ce1a3893d210843e1bf483b24b89ee24e894a18e860a24fc6) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x38491b12b08f8229c49b0a7826d09ac2fc20088c822dc29d09b829f09bc29a09a82)))) (T.N (T.N (T.N (T.L 0x93042470b2a2476d232ca291d0816b19f89a91c64a3b29b862013bc66a1afc6) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87) (T.L 0xac1e9c3b81c8c7ed12f07831ea07021e307260cb82081e9832f10bc2))) (T.N (T.N (T.L 0x38ace29ac5ab15b85ae15bc5af16e856a16a85) (T.L 0xac17c8ab814c8a9b05a05422aa05022930a7329b810c2bcca9f05bc1)) (T.N (T.L 0xad169c5b9159c59b152496d16789bd16a45b716985e0206899f1540a9a16fc8) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xf917d85cd31d85de15c4879152417c2bf45732bdc590021436f11411ef10a81) (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9)) (T.N (T.L 0x38cce31f85fe15ec5fb15e85fa173cc7f17fc5) (T.L 0x4b23e050629d8a9e0ba4a7c1708c6b0bf050232ccf6e0a7c26f09a82))) (T.N (T.N (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81) (T.L 0x6310248f22f3482c132cd3d225ca9701ac0fd231057b2a740652a6809501a80)) (T.N (T.L 0x360a4b16b08f8228c8ce172c58e1cf85fc20088c820dcb2e1cec54a14e85cf14fc5) (T.L 0x2b42b90af42a908ec8ae08e88af0ae82bf0aa82)))) (T.N (T.N (T.N (T.L 0x38ece39f84fe11ec4fb11e84fa133ce7f13fc4) (T.L 0xf813c8e8918c8ece29f04423bf04023930e73389800c3bcce2f24940)) (T.N (T.L 0xf913d84b819d84de10d0a791278bbc1bf44b31bdc4d03868bda1140edf12fc5) (T.L 0x2c68b18ac6ab18b86ae18bc60a1a2862a1aa86))) (T.N (T.N (T.L 0x91c18fcd1d18fce10e0a4d3e78c3d1ff47373fdcfc51068c4a1140fcf10fc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7) (T.L 0xf81fc87cd40c87de41f0fc21ff07021f207733cb82081fcc72f20bc2))))) (T.N (T.N (T.N (T.N (T.L 0x36114b18247f91c1878b163858e28ac5fd1c0444c40ecd2e28b858f14bc58a14a85) (T.L 0x3e44ce40f44fd10ec4fb10e84fa133d03f13fc4)) (T.N (T.L 0x391ce45f87fe1dec7fb1de87fa1f3d17f1ffc7) (T.L 0x2d0be07a70fd83cd43b42790df07970af42fc1cdc32e0bb82350cbc2ef0afc2))) (T.N (T.N (T.L 0x38dce35f86ab15ec6ae15e86af16e85bf16a85) (T.L 0x3849c90eb06ac169c49b027806d01ac0a81408d4c48dc49d01b809f01bc09a01a80)) (T.N (T.L 0x324c4b1eb46ad169c6de1b6c68e24f87a91408bc82edc52e24ec7da18e87df18fc7) (T.L 0x3e43ce2cf43fd0cec3fb0ce83fa0f3cb3f0ffc3)))) (T.N (T.N (T.N (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca) (T.L 0x9229c18920c8acd08a48c22aa48022b20a2604980082a981ca08940)) (T.N (T.L 0xac228c8b8208c8de32f088322a080222308b321ec908228886f1d289) (T.L 0x3e428b20f42fd08ec2fb08e82fa0a2883f0bfc2))) (T.N (T.N (T.L 0x1e3a900de3b4c2bc010826b19ac5a802f869d1acc16e19b855931bc6ef1ae866a19a85) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0xf827d82cd3cc89de09f0ec227f0902272093709ec20827dc21a09e82))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x4b17e46061bd86cd3e2c48e24f4f4200ac4fd18ecc2e27b893a323c48a10a84) (T.L 0x3e43ce34f43fd0cec3fb0ce83fa0f3cd3f0ffc3)) (T.N (T.L 0x38fce3df86fe19ec6fb19e86fa1b3cf7f1bfc6) (T.L 0x384c1b0ab06f81a9c29b067816d05ac1fc1808f4c3edc19d05b819f05bc19a05a81))) (T.N (T.N (T.L 0x38cce31f85ab11ec5ae11e85af12e84bf12a84) (T.L 0x3848c90ab05ac129c39b027806d01ac0a81008c4c44dc39d01b809f01bc09a01a80)) (T.N (T.L 0x324b4b1ab45ad129c5de176c58e20f86a91008ac82adc42e20ec6da14e86df14fc6) (T.L 0x2b41b906f41a904ec2ae04e82af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x91fc89891cc89ed0ca47c226a470227209732c9800827cc92f0c940)) (T.N (T.L 0xac1e8c7b81c8c7de2ef07831ea07021e307b31dec8081e8876f19288) (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87))) (T.N (T.N (T.L 0x92018ecd2118ede38f484243f4856393107b2db840c43ecb6f15bc4) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0xf823c88cd40c88ed09f0ec223f0802232087338b810823cc82f08bc1))))) (T.N (T.N (T.N (T.N (T.L 0x3633e44f6116c4cd31d84de11e449418f4c7e23f447b2dec81003bc34016fc3) (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca)) (T.N (T.L 0x38cce31f84fe11ec4fb11e84fa133cc7f13fc4) (T.L 0x39032d06b04f8129c2ed076c2790af41fc1008c4c34dc22e05ec22f05e82ef06fc1))) (T.N (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x3847c90ab08f8228c89b027806d01ac0fc20088c821ccb9d01b809f01bc09a01a80)) (T.N (T.L 0xe4f4b12b09f8268c9ce132c48e1cf84fc24089c824ecc2e1cec44a10e84cf10fc4) (T.L 0x3e42ce24f42fd08ec2fb08e82fa0b3c93f0bfc2)))) (T.N (T.N (T.N (T.L 0x2c58b15f83fe0dec3fb0de83fa0e2857f0ffc3) (T.L 0xf80e8c5b8148c5cd05f038317f030216305b3149800816885ca04940)) (T.N (T.L 0xf90fd83b819d83de0ef06831bf43021a306b319ec7081bdc3da0d287) (T.L 0x3e418b18f41fd04ec1fb04e81fa062863f07fc1))) (T.N (T.N (T.L 0x91fc8ecd1cc8ece0cf47423bf47023930e7338ec30c3bcce4a0ce83) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7) (T.L 0xf81fd81cd38c87de04f4ec21ff07021f2073705ec1081fdc11a05e81)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x4b47e45a70d6c5cd25d859b0de45c118f496b0ff45b70db8310026838041a83) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2c9ce25f85fe15ec5fb15e85fa173c97f17fc5) (T.L 0x324d4b1ab05f8168c99b0a7826d09ac2fc14089c826dc29d09b829f09bc29a09a82))) (T.N (T.N (T.L 0x2b43b90ef43a90dec4ae0de84af0ee83bf0ea83) (T.L 0x38484e36b04f8129c69b027806d01ac0fc115864c44ece9d01b809f01bc09a01a80)) (T.N (T.L 0x384e4b16b44f9129c4de136c48e20f85fd1008bc82decc2e20ec5da10e85df10fc5) (T.L 0x2b42b90af42a909ec6ae09e86af0ae82bf0aa82)))) (T.N (T.N (T.N (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca) (T.L 0x91fc8a891cc8a9b04a47c22aa47022b20a7b34980082bcca9f04940)) (T.N (T.L 0xac1e8c7b81c8c7ce32f07831ea07021e307b31dec8081e8876f15288) (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87))) (T.N (T.N (T.L 0x923c8dcd2118fde3cf484243f48563d3107334b830c43ccd6f10bc3) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0xf823c88cd40c88de35f0fc223f080223208733cb820823cc86f18bc2))))) (T.N (T.N (T.N (T.N (T.L 0x363be46f6196c6cd39d86ce15e46d41df073e17f467b30ec51003bc44022fc4) (T.L 0x390ce41f87fe1dec7fb1de87fa1f3d07f1ffc7)) (T.N (T.L 0x38ece39f86fe19ec6fb19e86fa1b3ce7f1bfc6) (T.L 0x39042d0ab06f81a9c39b067816d05ac1fc1808e4c3adc19d05b819f05bc19a05a81))) (T.N (T.N (T.L 0x38dce35f85fe15ec5fb15e85fa173cd7f17fc5) (T.L 0x384ac90eb05f817c919b027806d01ac0fc1408d4c45ccc9d01b809f01bc09a01a80)) (T.N (T.L 0x324b4b1ab45f9169c5de176c58e28f86fd140924c48dcd2e28ec6da14e86df14fc6) (T.L 0x2b41b906f41a904ec3ae04e83af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2c88b21f84fe11ec4fb11e84fa122887f13fc4) (T.L 0xf8128c8b8208c8cd09f048323f040222308b3209800822888ca08940)) (T.N (T.L 0xf913d84b825d84de12f098327f440226309b325eca0827dc4da1128a) (T.L 0x3e428b24f42fd08ec2fb08e82fa0a2893f0bfc2))) (T.N (T.N (T.L 0x92bc8fcd28c8fce10f4a423ff4a023d30f7b2cec40c3fecb4a10e84) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca) (T.L 0xf82bd82cd3cc8ade08f4fc22bf0a022b20a3708b81082bdc21a08bc1)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x4b4fe48f6216c8cd35d88ce1de488114f4d3e1ff487b40ec71003bc6804afc6) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd) (T.L 0x39061b12b0df8369c49b0e7836d0ca42fc3408dc836dc39d0cb829f0cbc29a0ca82))) (T.N (T.N (T.L 0x391ce45f87fe1dec7fb1de87fa1f3d17f1ffc7) (T.L 0x384cc912b07f81c1829b027806d01ac0fc1c0914c4dcd09d01b809f01bc09a01a80)) (T.N (T.L 0x39091e4eb47f91e9c7de1f6c78e30acafd1c08fc83cdd12e30b8ada1cbcadf1ca8a) (T.L 0x2b43b90ef43a90cec4ae0ce84af0ee83bf0ea83)))) (T.N (T.N (T.N (T.L 0x2cece39f86fe19ec6fb19e86fa1b3ce7f1bfc6) (T.L 0xad169c5b9159c59b06f45c23aa45561720eb714980083a9859f04940)) (T.N (T.L 0xac17d86b815d86de19a05832ea05022e30bb32db8a082fdc6da19bca) (T.L 0x2b42b90af42a909b85ae09bc5af0ae82bf0aa82))) (T.N (T.N (T.L 0xf827c92b928c92ce19f09424bf0902493127348ec60c4bcd24a18e86) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2ccce30f8cab28eccae28e8caf2ae8abf2aa8a) (T.L 0xf9269c2b829d899b0af0ac233f49023320cb709b8208329829f09bc2))))) (T.N (T.N (T.N (T.N (T.L 0x728fe51f6456d18971d918b39e51d44df132907f517b88981104628e4074a81) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2dc8b70adcab70b9cae70bdc0a7229c2a72a9c) (T.L 0x36222d1d60af94e9c8ed1f6c87922f47fd4c09c8c70dc82e1dec82f1de88ef1efc7))) (T.N (T.N (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81) (T.L 0xe1992c3f144257060a9c4215a6c4249ad849e1305f978e763b711663a613963b5127c4754a684)) (T.N (T.L 0xad3a9ceb939d94de52f4ec286a4e0287221b738b96088698eda50bd6) (T.L 0x3263098fe635b33b63678c8d69b1de63b61ef63835aad8c898987b71eb98bf62a98)))) (T.N (T.N (T.N (T.L 0x2dd8b75ac9ab25b89ae25bc9af26e896a26a89) (T.L 0xb42db0a8d0a90ba375911749c85b984624d23762469b02e433888b1d862250a8180580a87409da90f46b488b8a0227689d8536d579f02680)) (T.N (T.L 0xad269c9b9259c99b26f49837aa49027a31eb725b9a087a9899f25bda) (T.L 0xe1424d02720b46ac2e9c50b37b53b94d9d39b23b463488b1bbc2dac8290808b8c6c988b721b882e091259920948b521bc80a36688))) (T.N (T.N (T.L 0xad682e8b9691aa9b052674daa7a7bd6aa5a7b93ee4900c6a79f0542a9a05a81) (T.L 0xe17d72a52a8c6aeca08e838a2ca8c1aaf2854a7228e2a2ce844a8228b536d43a53654c)) (T.N (T.L 0x3e64ed52e0d46299d4673a6d47992d949e3ba54bd520d9a835a548c67994b752cd7903ec0b9f52a9a) (T.L 0x384fb13f6259c964ca933c9c62708b45f1a54a9ad15925ed4ae52674a6c6b91584f6128625243db52922a48f92979c6c1a6f5283560df6b1aa45694a10fc4a631f26189822e15992bb149462f16686ba14a85)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x2d2ce49f89fe25ec9fb25e89fa273d27f27fc9) (T.L 0x8d0eb4706069c7b91e2438e7af474218a40a91edc76e5fb977a5e3c38a0ca80)) (T.N (T.L 0x4b2eb07a723d89b81f7898e96f07421cf8ba81ded56e57b957a57689df24fcb) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83))) (T.N (T.N (T.L 0x4b26b4d5b6c2dcb9373898e72f4d4210f89a934edc2e73b9c3a71289cf24fc9) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2d1ce44f91fe44ed1fb44e910a473d13f47fd1) (T.L 0x32561b12b11f8469c4de136c47911f84fc44091c844dc41911ec41a11e84df11fc4)))) (T.N (T.N (T.N (T.L 0x8736b46a71ae464936d86bd190812b48f94a919217b718b92652bbd22a4afd2) (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90)) (T.N (T.L 0x2d0c397f1941e51395097d6df5b2190cb83c49d8b562cb49531d48e2e39a2b6a0cf3752ccf2e2eb9a60152953a54bcb8f6abda8a2ca8b) (T.L 0x32572d5f608632c9c2ac6a8daa70bb25673379d495ce1a4d778cbbc96f0a1605095be0b21a8c2eccb265c981260a21a2254942))) (T.N (T.N (T.L 0xe14d7225288c6289184a2348a19bc188a465487122266c9864488122b514e9ba516001) (T.L 0xb414b4e8d06905068885b2135905ed9a605468a2ccde8b3a12419362b69a505816caccfd895a1fe8610a841b998778bde2e560d611f8b7e2)) (T.N (T.L 0x9c77248c620d881e653a05c854a16477348b84d1888b2b39a187490c2c3a49dc723061e84cf48833a0d32b2aac584331218c4f8933721b85224eec5d0206a3ca907d9af14813006aa85) (T.L 0x3488d2649cc1e87c48588eb055e84863b814499326a2ce8b4dc48188c6084d874c8d36618c9e76393818da05c268a41a81409aeb4f108848d320b329ed82e0599d7a627dd8f38bc18a38a93))))) (T.N (T.N (T.N (T.N (T.L 0x3e49ce84f49fd24ec9fb24e89fa273e13f27fc9) (T.L 0xc91eb51060c2deb9473478e7af511610a41a945ed96e67b997a67287cf1ca81)) (T.N (T.L 0x36194b3eb4dac4e9cd8b3238c8e9cacca84c0938c4ecd36e5cb8c8f30bcc8a30a8c) (T.L 0x3e478b4cf47fd1cec7fb1ce87fa1e2933f1ffc7))) (T.N (T.N (T.L 0x1b24254a727d89cd526c26d08f54421dac2fd50dc99d0a64235267c29a09a82) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2d4ce50f94fe50ed4fb50e940a533d43f53fd4) (T.L 0x1e261b1eb14f8529c7de1f6c7791df87fc50094c850dc7191dec71a1de87df1dfc7)))) (T.N (T.N (T.N (T.L 0xc95c6cca44ab5ca7729c521466c5495ed859e16052420e74eb715660a616404b5167c5201a685) (T.L 0xe439e2087192de4b46346a173e0da710180215d90e8949190126d9c49b1091c8619b4497110a0290121a48813202654ed9b710b99443198485192916510a98)) (T.N (T.L 0xe5639812d74b3139709816e05b34c68b84849d8b5e2cf495b2d78e3e39c2b720d23b5ecd22e3eb9c60292973a5d28c6f2ebdc8a3ca8f) (T.L 0x32592d6760d633c9c6ac728dca71bb27466379d4964e1c4d778cfbc9da0b160d097be1b21c483188c2664983261a21c6620946))) (T.N (T.N (T.L 0x29c2b90af42a90adc2a60ad42a50ae82bf0aa82) (T.L 0x2c659c6dc8d4b623438d23c8d528a60a8956248b90184b186c90e3470722926f2d8867e388b60250a2954a509775096bd0244ed18931a7334ed8b70110b1188cd6518895f857d2988f0ed40ba02fc0)) (T.N (T.L 0x9c7724dc634d8d1e693a25c8d4a3216334db85518d8b3b39c18746182c4249dc737063e854f4d83420d52b3aaca846321f8c578953735b8a2256ecad0346a44a6c7daaf288150072a8a) (T.L 0x348dd2686d82d23c4d5892b0a5e8c864b82849a3273b48b921c4d496060d4d8f4cdd36a1989e763958191a0ac270a43a82809ceb2310d486d322622cedf2e0d99d3a7e7dd2f20bc3ef20a88))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x12caa41ab4bf933d8cce2a3a57c390863e2bf4c7b5db97ee5de974a28e8afa5cfca) (T.L 0x2b44b912f44a911eceae11e8eaf12e84bf12a84)) (T.N (T.L 0x2d18b45f8cfe31eccfb31e8cfa322917f33fcc) (T.L 0x1b1be0ca71a9c3b8466c36d0df0c832dac3fc32dc39d0e643b50e7c39a0da83))) (T.N (T.N (T.L 0x2d3ce4cf93fe4ced3fb4ce930a4f3d33f4ffd3) (T.L 0x4b3be13060a9c4cd526c46d10f541639ac4fc4edc49d12644b5127c49a11a84)) (T.N (T.L 0x32564b32b14f8528d4ce332cc8e68f8cfc50094c850eda2e68ecc4a30e8ccf30fcc) (T.L 0x2d4ce50f94fe50ed4fb50e940a533d43f53fd4)))) (T.N (T.N (T.N (T.L 0xe13d8c64b5d397f92fd8b5b4bb15b8548d58b2b78b496de4b7c34aca6b2008d4c8f895b354b8a6e2111eee952973a5cbca5a4a28a) (T.L 0x385c2d3db096328da05849492068224f673e2422470e1c4d7b8ca293da08422358d690321c8c2acca263edcf378221c225cea3)) (T.N (T.L 0x32572d2b60d633d2e2ac7e8df0b8a24a67266c8495ce1f6d238cf292af49833cae6be4321f8c3eccf262adc93b8a21fbb9cea2) (T.L 0x1e2227189c31b0cb45f8888576426609b84049967162df76366c6345f9c66d1a39f422e0d07d352222618983190eedfae7c946250c6832f0abdf9a18542))) (T.N (T.N (T.L 0xe180d9c094819c9807352240892094065073d49082fd4a105d19064b372cddc11937676024c12) (T.L 0x87149e08783c52ad1d6c7314bb609b04d1c86179e08681242bd82f47971f092014aa47c472747b78045b116199eb51cea09f069474536681)) (T.N (T.L 0x78a748d1b649c936852cbf136b075234c687476e07127738bce9dc4d34a12484d874cddb661899e663a6c1a0a49c27cfa73e2ea0748793243784ecb6664cdf702d2a61a2128bf02f3cb4060fe7) (T.L 0x3849b1276199c664c893249c527093a4f1854a10e7d919cd3736846366c5ce7d8496120619242524d922248992679c5c184f4d426109b6b16ac73c9e109c48531b26149826e1c8a6bb1c9456f1e685ba1da87))))) (T.N (T.N (T.N (T.N (T.L 0x3e47ce7cf47fd1cec7fb1ce87fa1f3df3f1ffc7) (T.L 0x3246ad2a9ca091ae4a672b346346871a926e048bd2a0cba928650a25a98ac5433c6)) (T.N (T.L 0xac2a8d3b8288d3de89a0a834ea0a024e313b34ded8084e8931f89298) (T.L 0x2d38b4dacaab29b8aae29bcaaf2ae8a6a2aa8a))) (T.N (T.N (T.L 0x1b1c258a71fd87cd63787791cf584219f87fd60dc7191f747351c687df1dfc7) (T.L 0x318636192c6c917c5b5c6c186746fb25dc6f357129a6c0670090e1890d0d716cb0b79412466d01f0cd64150c843b11d8c2f6506e03750774011df541d50)) (T.N (T.L 0x2d8ce60f98fe60ed8fb60e980a633d83f63fd8) (T.L 0xe12dc8d27121de3917d0cad3d60cf2369c4528c859743370cb93d9cf9b12e41612c90b6d3ce0d922f9c4c173a4fbd3e0d18355ac40172a45a905a4fc4723152612dc43b1598fbb042112510e855a9e684ba06fc1)))) (T.N (T.N (T.N (T.L 0xf93a9c38951d8eed1d25d793a7982953f4e260e983e01869d2f1d408ef1efc7) (T.L 0x360e785a1c2270a85af43960e0608180dc384a5cd106206145b498e19f162918a40542e749735a21b0496d49a524140)) (T.N (T.L 0x2d48b50ad4ab50b94ae50bd40a522942a52a94) (T.L 0xe130e4f63209c5093d60b063d499987370bb8359c5463f79e9b162d2613090c493e48ce716392c12da0dbc345811611095fd11220485588826149813b133246614ce4bb2410b25147de1a04e846516685ba24fc4))) (T.N (T.N (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83) (T.L 0x9c2349d8719c9c8d0a908a70191a316f71d982049d126e242b901c4e243585a348060e8e0ad809422065bc325d0c43a1259d4131cb700cdbe541d4f)) (T.N (T.L 0xd841a1cd851a1de8525f4d8679f3d87f613787de1d02c69f2f6140bef62fd8) (T.L 0x348bd2724d91b13c4b5866b085b3d90cb82049c763f784b915c4b616460b793f4cbd3724999e79e44c18da08c254a41a820095eb1710bc48f215b334dc42e0599e35127de1a10bc1df10a85)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x21c84e97e4cf632248b92a25276326d19b2a78ae928a48294a0d36b57f4c010eac77d30659c879216b30398a26222137730213f7312991a45a95) (T.L 0x2d38b4cad3ab4cb93ae4cbd30a4e2932a4ea93)) (T.N (T.L 0x2d28b48ad2ab48b92ae48bd20a4a2922a4aa92) (T.L 0x9c4390eb12a34b709b82ae12234a2c69b11b44682af0abc4a0d26b12a12024aa41284a119c475214b320984b7122122248212a2489444a19a84))) (T.N (T.N (T.L 0xa403c455b96e00cd322554630e0549961a5bc025272954f4cd92cdccdd2ec071a33c05) (T.L 0x3245f93fd8f0917356763f345343060c929750b3d5858efd3c64ea63fdcfc53b3c5)) (T.N (T.L 0x384d8d1dc8e871c9c74e93e580d65726f2381995b6085c317a247cd8d1898b2b394613490d92361878e2b05e3d8cacaab21f63c47a327e6609872e29ecb6662ec80843de3d024e9a1a25e8baf204260052a88) (T.L 0xb11f618d2249cd1b0e8475862b085226b445e98c59b8226c1b911c49616060938534c98636d816d04a4dc250a446b0409beb12107c852dc16e05109226869c9f05bc1af126812a11a81)))) (T.N (T.N (T.N (T.L 0x1e171b81c97f92bd8ab968c57892fb4cb9319cc8b8f7959b3378ab6336cae932f4c7c3798cb731ed96e26c027a667cca009a87) (T.L 0x6c274958715c958d0bd0aad0990cb867715ec244954612242b908911242c6207169b568e0b2d7941f065681e5c5d16b1259d392152e08cd8e539d4d)) (T.N (T.L 0xd8358d04b82b5958369d90b82e59ed266d967262d16d1ed89cb82789c137a49bd260cefe2af91488adc93b81ecabb93ee0602f6999f1d2880a80c279a65fca) (T.L 0x78818cbd274b43a167e200937e0af6116c45b366196426e11232c49d7613b436164d183881e4de32f4dd791204916120d12907f0ad713118848d220482188b371221b77102203510541))) (T.N (T.N (T.L 0xe43cda109541a198033552405e6594025063d55081fd56103d96864a3728de1118a64be014c04) (T.L 0xe42d7215284c55ed3d9cf3486d8fc156f4f0157121e63edcf4484121b519e9ca51a546)) (T.N (T.L 0xc96348d1b749c9367d2caf136b06523591c747ae06127b38a8b51c4d49612474d7f4cddb761899e76394c198a494289acb6b22a06c499322b341b886675dd97029e9a1a1d28af02b3ca406da8b) (T.L 0x3849b12761d9c764c793249c32704e44f165499f910858ec2ee0b46366c3ce89849611c61d242524d921e48992779c3c17da08426e0d46b0ff442852109c47e314260c9813b10894bb189433a12683ba18fc4))))) (T.N (T.N (T.N (T.N (T.L 0x1b24250a727d8989437897924a504220a43a940dc919277493524689df24a83) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90) (T.L 0x9c7391ab10a34370cb836e1023426c49b1db476836f0dbc420d06b1ea100243f462842112c45e318b32c987b71e2102240210a2409471a11a87))) (T.N (T.N (T.L 0x29c3b90ef43a90edc3a60ed43a50ee83bf0ea83) (T.L 0x723318687892c6c92290ba3294980618853dc3b348b90890d7150b0acb22d82d43af11975b4549d5acca6246dc2117ccd25153cdde55b288b508288cf22e82)) (T.N (T.L 0xb180b4a87289ca4e7fe515c541925b4624acd7518c8b37398794524c862a38dc164f5d292a0e22b34055ab2df5d8c8b9912629ece6646ecbf77740cda44e937a384218a34018) (T.L 0xb12b611d2324d11b1a84a5846b0b5232b475e54c52b82f786b91dc4c614460c4d874cc92471d9791af1ec260a477e18094eb1e10a4c7cdc67b1910c224f6a01a19e86af1f7c62a1dfc6)))) (T.N (T.N (T.N (T.L 0x16c16705ac15605b815905bc15a059416a05541) (T.L 0xd86d2c2a43eb12a34a9c5b84a245186ed858e1604f97207562615453a61715625163c54582285)) (T.N (T.L 0x2d74d914b6eb525c829d20b6ee52ed326d267322cf6d2ad8ccb6e78ce94ba4cbd30ad4fe36f8f4872dcc3b6decdbb7fedb603b6929f2928b0a6c4209a49fcd) (T.L 0x786d8ced25cb46a14be1bac4fe0da7116c75e826126432e0f2338497761fb466148d11386cb0fe33b4d7791e04c161e0cfbd1bf0dd71f111486121b482d88e2612214771c21b2512546))) (T.N (T.N (T.L 0x2d26b049b0f8c8bc12048970dac3a811a431936cc49d0db83594e7c39a0d943950da83) (T.L 0x390ed261c928d22344091260b983b35c12608d189219c28e21b42bd89f1216655123c6b5d9d162453482875c4c68996734a7426e08458115375c336815c4572288)) (T.N (T.L 0xc9449cc36692cd0d6bd925e48860dc6735a126738dce7d251492935adb5e18c9e5e39ec1560602930f5a835909c6b39acbfd4a1204c71ed36e2c89670346917a4c68a6f2fc0dcf35014) (T.L 0x384cb1336179c5e4ca93309c63654b44f149492ad10851ec3ae0e46566c6b91184c61286172431355922a48c925f9c6c169a0b42510986b1aa443c7e10cc469318261adc62e1089ebb109462f12686ba10a84))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2cc8b30accab30b8cae30bcc0a3228c2a32a8c) (T.L 0x31834e9ab0ca333b06b81ae0c23326c29b25243681af06bc320cc1602a0c5622ac52832114c86d210263b989b72620c223020ca2331431a08540)) (T.N (T.L 0x31924e8eb0ea33bb46b91ae0e233a2c49b1a786e91af46bc3a0ce6b3ea0e023bf87283a117c471211732b986b71a20e223820ea2392944a11a8f) (T.L 0x2ce8b38aceab38b8eae38bce0a3a28e2a3aa8e))) (T.N (T.N (T.L 0xc91e4da361c6c71e97d0a09402d2646b347cd43795ce40909926b1c7cb4350a3d1c587fd43653191e31c3b43764335fde4601ac061f977d5) (T.L 0xb668d9b495725684ff14171552556c0dc559da9b01853341de4a9e6af5a9701ac0014364ab7684540494d5df529680)) (T.N (T.L 0x2c45c94b4882719c994b1e845585be0a0e517a2cd6f3878b3dc48494860838474c8861a38fc15ca467c2a0d8c244acf3e1facf8417211b325ed33b1d1082261c073a1fc07af3c80fcf1cfc7) (T.L 0xe119c8787149c5390fe13ac3d722f21e8cf5b58852316e245b83d1888b26e4161189064920e07921a185c16fa0f2915094833cac9016ea43a904a0fc46e30fe23c9853b0c88fbb04314da58e835a5a289ba06fc1)))) (T.N (T.N (T.N (T.L 0xc954b4b367bd09092c19e5e7bb47892d19ede7b9c7292ea4b8202fa28428ddef77a4041f7b7de6a41546) (T.L 0xe41d71e060884bcd6919a347b1e6812cf5a541921e3798dda447811e2534942f526545)) (T.N (T.L 0x78818ca1b6d393a15fe20091be46f6196c66422e0d12722e4de198573458e20791b8cadb6e3a481210898335f8ffd1b11648752208c2accd7b3e219bb50220f71ab946011e94a010a93) (T.L 0x360627052e0f41ab14581a8d40b82e14dc199c367222cd6d179c3b60f2e06d0da07bc1c581424d08ffe25224260c9813b81ec9660fee0250cea09f142a08a35fc9))) (T.N (T.N (T.L 0xa4028425286e00ed422504654b0234871e5bc0250a2942f509d10dd59912c021f56802) (T.L 0xb410e498d0690406848503155904dc966044686243890ae403455361866a5048140ac8fd85597a902107d15398a7787de1c524d5f8f0a282)) (T.N (T.L 0x9c73246c618d861e6d3a45c5d6d2215b346b8291868b1f38f1870908382649cc71b05f6828f4642660d12b1eac4842311f8c478913719b842246ec4d01b6923a4c7dbaf10811003ea84) (T.L 0x3486d26c9c82d0fc46584ab045e5d912b81049b323fb43b90dc466149245383f4c6d36e1889e72391c189a04c23ca41a81008feb0f106c48b20fb31dcd42e048937a606852f0cbc1ef0ca83))))) (T.N (T.N (T.N (T.N (T.L 0x3e49ce88f49fd24ec9fb24e89fa26e933f27fc9) (T.L 0xd236b13a34ee131836c93bc4e0ca9705ac1a84f10db34e741453e6819505a81)) (T.N (T.L 0xf86bc9acd88c9ace44f62c26bf1a026b21a3788ed1086bcda4a44e91) (T.L 0x324f4b5290af82e9c25b0b34f463e6c2346d24f793ed876d1cf4f97090976b1dad4485edc7b709b8266089474a52545))) (T.N (T.N (T.L 0x1b27e4da727d89cd677897924f594221f89fd34dc919277493524689df25fc9) (T.L 0x318836212c8c91bd0d58341887437b24dc37358129a6c0670090c3890d0b7174b0a79412486d01f0dd64150d84331208c2b6506e037507740120f541d50)) (T.N (T.L 0x2d9ce65f91fe45ed1fb45e91fa473d97f47fd1) (T.L 0xe129c8b27161e1391bc5fad39725f22e9c5529591e317fb4eb9399ce9b16e42612890a6d38e0b922b9c5c17fa4ebd3a0d28359ac5017ea46a909a4ec47e3162616dc53b1998ebb082122514e865a9e685ba0afc2)))) (T.N (T.N (T.N (T.L 0xf9329c48955d8ced2526079327972957f4c2612984d01c6a02f2541cef26fc9) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2d58b54ad5ab54b95ae54bd50a562952a56a95) (T.L 0xb16f60a273c6c7093960a063bd87dc2a6c6de1e2d4617d3616d1ba67bc2df873d17f454858982371c6477b1d124f71cd471a1de87df1dfc7))) (T.N (T.N (T.L 0x2b44b910a44a910b84ae10bc4af12e842a12a84) (T.L 0x6c374a08721c9f8d0e852a70190d3177720ec344a01276243b901c4c242d85c387860c8e0ed80c177066bc365d0c4331269d4231eb700cdde541d4e)) (T.N (T.L 0xd8c1a3cd8d1a3de8d2624d8e7a23d8ff63378fde3d0286a26f4540aef46fd1) (T.L 0x348ad27e4e41b17c4a5893e4e5b3885eb84849f763b785b919c4a247860a793b4cad37e4a49e85e45817af12c258a42fd38096eb1b10a847b216b32cdc52e099a135167e11a14bc2df14a86)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x4e6fe4e0627d8ecd5378e8e54f544205f94fd39eda2e57b957a6b68edf39fd4) (T.L 0x2d8ce60f98fe60ed8fb60e980a633d83f63fd8)) (T.N (T.L 0x2d0f398f19b1e6d2cdf9696da5b2d90fb9204a59b677ac496f6da9e6a39342410b1b76adc86e4eb8cb02769a3a75bd32f25688dfb1a93) (T.L 0xb16b60b634c6c4582160ba713d84dc2e6c5de12e40186cb096d1605bbc30a41bd02a408c4c98137106442e0512bf710d441a10bc1df10a81))) (T.N (T.N (T.L 0x318e36906ce4b2fd1158456ef744624ccd3ae49463a2c8cea8620617cd1049bcb0f79367af8e86f49c119511917d232192f64d2e2374d7734232f018c06) (T.L 0x3246f947d91091b3577647346343860e868350d3d5c590fd44650a647dd1c5433c6)) (T.N (T.L 0x384f8d21c9087209c84ebbe59ac59730f2428d65b65925319a248b85918b8b333a4613c90f923e1888e33066e858accab24a16c49a316e2589882e31ecd225aec90c7a896d02f2ad1a2de8daf248160092a89) (T.L 0xd865e0dd22c9cf1b0d3a7a121619ac2548b0e79919748ae091288ca49b022d6712d859182f4cbd38a18f9e96061c291ac00273ad6842132eb701b8066946a59f95bc0af5a680)))) (T.N (T.N (T.N (T.L 0x2d5ce54f95fe54ed5fb54e950a573d53f57fd5) (T.L 0x275eb4aa72ae4a6d5ed8abd2a5c62b60f9fa92921ab728b9865433c52a62fd8)) (T.N (T.L 0xc968b5ad83dc964ba2b5ba76ee5bed2e6db672e6c88b4925a6d2278bc13ef4b8341f93be4b125b72dedd7b4decc889fddb6035293fa308277f4dfcc) (T.L 0x2b41b906f41a904ec5ae04e85af06e81bf06a81))) (T.N (T.N (T.L 0xe445ca9ac1fca9ec1ae072401860e81a507681d080a81e103d17864c3731ce911a664de018802) (T.L 0x3a9cea5ac7ab1db87ae1dbc7af1ee876a1ea87)) (T.N (T.L 0xc96748f1b849cb72792ccf13fe16523c865749b362129b38cceb9c4f4965248385b4cfdb8618b9e863ad8194a4bc259acd6b27f1684972167379b896684cd670312ad1a2128cf0333cc4071a8d) (T.L 0x384bb12f6219c864c8932c9c32700b42f1894aaad08859ec36e0d463e6c3b90984b6120621242d24f922248b92879c3c189a0942710a46b0ea423cba10bc489324260c9802e088adbb089432f0a683ba08a82))))) (T.N (T.N (T.N (T.N (T.L 0x3854b141b14362824ca72bd8a895ee5846299ce762918061431ca9443053420e0d4290b2229d3898c372864a2609ecd88899a0dd2928a1a28942df28a82) (T.L 0x1e168d50d93c6209c40604246ed52e0b237ac96bd50584837aa0b5615a501daadd0625898437246442510684ca18141)) (T.N (T.L 0xb5e4b44256ad2e9cb5b2fb56675a2cc3465b567936d969e59a106b610936b49ad1484d890b72cb8cbb636964a45a92) (T.L 0xb15b60d63486c8582d60da71fd88dc366c7de233936174b0c6d1ca59bc39f883d1bf468c4898337206487b21127f720d481a21e88df21fc8))) (T.N (T.N (T.L 0x29c2b90af42a90adc2a60ad42a50ae82bf0aa82) (T.L 0x723718672752c6c92690ca32c2d90618857dc3f349b90490e7160b0bcb26d81d43ef15976f4589d6eccb6256dc111a5de35163ce6e56f289b504289cf26e81)) (T.N (T.L 0x3621786e7218d2e1cb1b353a95c8971a0b5d6d5216624bcd9a2cece7c62118664a1862ed95c188f66292d0a32b39f8f016aaccbe32119c489323e65498b7b3eeccf79b40dda54e97af3082a007ea8c) (T.L 0xd855e0fd2364d51b18b43a12d615ac3148dad1d9157476e0c1275d9ade1ae47713585518374cdd3764959e8605cc27ca430263ac7842d3293718b83225c6a19f84bc3af1f7c6)))) (T.N (T.N (T.N (T.L 0x16c06701ac05601b805901bc05a019406a01540) (T.L 0x38606c79b0d87409c55849492a713b27466f7942481c574952190bc9da0b97265c4be1321d8c58990627adc9b71221d6626d44)) (T.N (T.L 0x32563975b134b92b5da7742e0895625d8b619cd672e6cb497b9cd297706142420d37e4b1214842dcd3b80ba07b49ece888d99eee8128c2f81292ef81fd2) (T.L 0x1e242721c924b40b46f880856643660db84449c67199c323466c834579c86d21b43970e0d128472202622dc86e21983590c948b521bc86f0d6839a22546))) (T.N (T.N (T.L 0x2d2ab039b0b8c9bc0e0499709ac2a80da42193acc39d09b82595e7c29a099429509a82) (T.L 0x390fd27cda38d27247091e60c983f363127c8d589259c18e25b41bda8f6316895263c775e2d17e457482c7654c9899b7b667416e0445f116376533741634596289)) (T.N (T.L 0xc9549cd36752ce0d7419d5e99919dc8b35d128b38ecea5255492d366db7218d9e723a8c16a0612934f5d836f0a36b3daccfd761214c95ed76e3089b70386957a5c68b6f33c0ecf39018) (T.L 0x384db13761c9c724cb93349c63668e47f85d6d9ad0c855ec3ee0f67666c6b90d84d612c61c2435b59922e48d92739c6c175a0c426109f6b1aa433ca610dc47531f261adc63b1d999bb0c9463a1e686ba0efc3))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xa4028405b52e00ed3a24e6750e047952d94bc02510293af4ed91dcd2dd1ec006f3a800) (T.L 0xc910252060bd9acd4a6c16d04f528318a40fd49ed89d066417a627c19a04a80)) (T.N (T.L 0x3618ad182ea9892e198b8b79b185e3aa2b4d08a7b51b947b32220fb51e946f5128cfa1dfcc) (T.L 0x1b144b2a906f81e9c25b0bb1467626c2384db587922c949e61f0c970908c6b41aca4831cccb709b82660b6984a2a543))) (T.N (T.N (T.L 0xc91e4da361c6c71eafc4f09368d12147347cd37795ce3585f926b1c7cb375193d1d084fd37459191e3113b377696616891d011c041faf7d5) (T.L 0xb518d47184361284bf1357150610242ed459dade1091d341ce0d4912f512b45f84013476db76845304acd60f564282)) (T.N (T.L 0xd85b4882719c994b1fc48585be0f5220393645b35cce1e2cb71218561820e0fd3236db861a79b8e2f0578178a467c6708f2b2dac5c83dcd96e1599b701c69b9f6dbc5f01ebcb202f3c7) (T.L 0xe119c87270cd884eb7e56ac2d728f21e9c35b5991b3173348b82d1889b0ee4261189064920e07921b9c3c173a0b6815093832dac30172acfa908a0bc47230b260edc33b3c88bbb08313250ce8f5a5a683ba0afc2)))) (T.N (T.N (T.N (T.L 0x38526c4a3459300da30914185068fb6a671f78b4951e53492e4806848a454202041be2711f9d1d8806248985378e22c2260ea3) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x12d4f91bd860b156c6ec86e0a23862e98b14d162c85e46cb5238c7c42f0a4240ac54881cd0b32a219ae4de936f302858a15a8c) (T.L 0x3258784db0c4b96b13a34c2e1895ae1323519c8760f79e38539c8c11b05b160908b7e4311b8c509823b84ba17b40ec388a4894ee846822f85290ef85fd0))) (T.N (T.N (T.L 0x271f1953657c51ad157933147b4dce18d26861f1d5c7ae79dbd36f45810b0910146a45c49876237544601164896b514e9b4a1a945100f3c6) (T.L 0xb41634f8d0a905069884d3154c4bdcafb0d469a6c4de9b391345536686135138135ac4fd45597fe46107d14c984779bde6c564d641f9b7e6)) (T.N (T.L 0x9c7b246c618d861e713a25c5d497215b346b83d1868b1f38b18789084d7249ec71b064e83cf4642660cf2b1eac5842321f8c3f88f3718ecb223eec5d0186a74a747dcaf1480f002ea85) (T.L 0x3486d2709c81b0fc46589eb055e5c85bb81449c322f7838b3dc464958606382f4c6d3721889e79e43816ef05c22ca42a81408beb3f106846f20bb31cdc32e0999e350e7de1a0cbc2df0ca8f))))) (T.N (T.N (T.N (T.N (T.L 0x367be4cf6316cccd61d8cde31e4cc13cf583e43f4c3778ed0100b7cc8090fd0) (T.L 0xe42960c0615d0cdc3118f716ac94c178f4f542311ee250dcf44a411e3558d45f53f54f)) (T.N (T.L 0x2d8ce60f98fe60ed8fb60e980a633d83f63fd8) (T.L 0xd8209cd581e9cdf912e19dc219cdce3d8496d3618db6372d6811da12bc285824248f8f4845ccb6248ecf3b12228771011c4a3ce8f650cfcf))) (T.N (T.N (T.L 0x3a3ce8df90fe41ed0fb41e90fa433e37f43fd0) (T.L 0x6c2749f9369c9dc917d0ba70591a316f71fec2449f126f345b905c4c242985a716460ccb16d81d42e05ebc265cec43211e9d3a31cb704cdbe53916a)) (T.N (T.L 0xf943d90cd8dd90de4126279427a23d8ff50378fdd0d0206a2da41408df42fd7) (T.L 0xe425e0bd2224e61b10b42a11d626f82d4885e85909747736112751aade122d5712091c18234c8d3764a69e8205c42a0a420267ace841d3283710b8266806a09f80bc2af3b7c4)))) (T.N (T.N (T.N (T.L 0x2d4ce51ac6ab19b86ae19bc6af1ae866a1aa86) (T.L 0x6c224d18714d8e4b37d0a5b0190c316a611ec20493671738d6700912242d85b3875b56cb35b40941e05f681e5c5c46a11f19352146e00cdac535d4d)) (T.N (T.L 0xad1a9c6b9199c69b18d0d6d1a7a3bd1aa46b71a98690186a39f194069a19a91) (T.L 0x318df82a9c25b096cdcd36e1146359c29b08d094935e4dc735b423d35f0a424dac28474dcdb70a219590ad421a356829a0a544))) (T.N (T.N (T.L 0x95fd9bcd5dd9bde6d25e4d9679e3d5ff57377fddbe01469e6f4140aef42fd0) (T.L 0x349b726e3458d0fc5b5c6d49b746e60bdc6f35512966c1670490c3898d0a716cb08793a3856d05f09d639509843311f481f64e6e0774e773811ff539d4e)) (T.N (T.L 0x2d7ce5cf97fe5ced7fb5ce970a5f3d73f5ffd7) (T.L 0x3848b12361c9c724c793209c48780b43f4254a4ad0991cdc26e0b12926c4b909848611c61c2420724921e48892739c4c176f0b42660e76b12a423ca2108c4763272612dc42e0c8a7bb089442f0e684ba0afc2)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xa4068415b6ae01ed4e2536768e07796ad9abc0604d294ef53d928ed8dd2ac016f4e801) (T.L 0x6c274918715c921b1fd0aa704853316f711ec24491671b347b904d11242d85a7169b55cb1ed818122053bc265c648621299d35212b705dc7e535d4c)) (T.N (T.L 0x3258ad242e99896e1e8b922c818763a9833508f7b69b9a7b46222fb69e9a6f69291fa29fd1) (T.L 0x9c5f82a9c35b0d6ccec6b36123a59c39b0cd172ca5e4ce715b437c45f0a4244a428482dc5b70e219590ed436f156839a0c542))) (T.N (T.N (T.L 0x252f67260ecd49d9cde70902866f51e3d49082fd4a102841244d192b8861fab7dc) (T.L 0xb568d5b49c727290bf14971c52716c0ed399ce9b006273428e128e1af4e9701ac0014876cb73845904a8d62f579680)) (T.N (T.L 0xc95f48c2725c9e4b2bc4c58afe1452303992187360ce2b3a871312571830e14d3336df862679f8e9f05d8184a497c7b0946b2cf8ac851cde3b2999f702869f9f7ce8af02abcb109b3ca) (T.L 0xe125c8a27109c24eb3c60ac2d726f22a9c452988573183b0bb82d18c9b12e4361249094930e0a92279c4c181a0bbc2d099839dac40182ad4a90cf28c48232726109823b508a7bb0c3192510e945aae684ba0efc3)))) (T.N (T.N (T.N (T.L 0xac428d0b8408d0de6ef108342a100112310b341ed308428906f61293) (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90)) (T.N (T.L 0x12daf927d890b2d6c9ed62e0f67622e8de24e1e6d61e49db623917c55f0d4254f8b4889cd5b33e21eae65e996f4428bdf25a91) (T.L 0xb16360963446c5ac65609a367d85dc266ccde16e426180e0b9e33a27bc29f85bd0aa428c4498337146457b15123f714d451a15e85df15fc5))) (T.N (T.N (T.L 0xa403c465b6ee00dc3a252676ce06796ed9bbc02521294af529d22ddb9922d489f6fc06) (T.L 0xb420e4d8d0e908f6388523171908dcaa608763a2cccd1ae403471e4e926e5088148accfd3958ea90210ad167892773bdcec534d65ca1b3c6)) (T.N (T.L 0x9c87249c624d891e813a45c756d76487349b8511898b2b3a4188490c38364a1c727065e850f49427a0d42b2aac884331258c538943725b882252ec8d027697ca9c7e0af208140092a88) (T.L 0x3489d2809cc1b13c49585eb085e75917b8204a076766c28b51c49615c6094d974c9d38218c9e85b42817da084291ac2a8200a4eb53109847d324b32adc26e099a1b50a7e19f09bc29a08a94))))) (T.N (T.N (T.N (T.N (T.L 0x29c2b90af42a90adc2a60ad42a50ae82bf0aa82) (T.L 0xb15db0c871c6c9ac3160d060fd89ec32245cd273a0613d2518e1650cbc31f893d27f494c72dc837246497b25126f724d491a25e89cf25fc9)) (T.N (T.L 0x3255ad302e6988ee548b8b79c18663a62b5908e7b5db977b42228fb5de976f5d290fa35fd0) (T.L 0x1b174b3a90cf8369c35b0fb17239a6c3344cb263842d876d1df10970d0906b1dac44842dc7b70db83660c9476f12545))) (T.N (T.N (T.L 0x2d2ab039b078c8bc0e0489705ac1a80da411936cc39d05b81516e7c19a059419505a81) (T.L 0x384fd27dc948d23246091a60bed9f351127c8d389219c08e21b40bd9cf51d66d5147d6f5dbd17c65a8c307684c9099a73527406e0045f115b75b776fd5b756e288)) (T.N (T.L 0x3253394c9cc726d2cdf847c910e597946463721cd7738d8b3d2531c64e11db7218c9e7238fc1660602931f1b836b0912b3dacbc845cdb6e2c89a70346933a7a7dc6f2fc0daf3f3cd) (T.L 0xe131c8d2714d99391bc54ac3d714f2369c552508537453b0fb83c8cf9b16e43613090c2c3ce0d92339c5c177a0f682d096833dac50176a46a90ca0fc47630f2616dc53b1888fbb0c3162514e865a62685ba0efc3)))) (T.N (T.N (T.N (T.L 0x1b2ab049b0a482bc110829708a41a811a429d36cc09d0898159567c29a099429508a81) (T.L 0x8d13e0cf6201809837b152396244242d367491de48812ef157c320e56b24a4069263254c94989b7249808871dda253a14425001408a25a89)) (T.N (T.L 0x12d7f933d8c0b2d6cced56e0e67562df8b2cd186d55e4cdb563907c4af0e4248acb8485cd2b33a21bae59e966f4028b8a2da90) (T.L 0xb15760c63406c7ac5960ca35a9c4dc326c6de1ee441850b0b6d1a054bc35f872912a44483c98326106477b1d125a6109441a1de87df1dfc7))) (T.N (T.N (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81) (T.L 0x1c8cc614d9b4b17248392290bf230185647bb51cd22e402435c5649172c8b6035162946f519769094d15a75a8c71893b700462dda0cd4515b95ab500288cf22e80)) (T.N (T.L 0x9c8324cc630d8c1e753a25c656d3216334cb84518c8b3738f18806184d764a0c733061e844f4c426e0d12b36acb84631218c478913730ecf2246ecbd0336934a787ddaf2c811003ea8b) (T.L 0x348cd2764d31b17c4c584eb0b5e65913b82c49d323f785b919c4c614c60c383f4ccd3764939e81e458172f0bc23ca43a82c08feb1b10c847320fb334dc52e0d9a035167e01a14bc3df14a86)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x8d186d527186c91eabd0b0944186646a246cd47797ce4490c8656186cb4704b2919082fd476549d212137b1e648bb5e988d011c046f5f7d7) (T.L 0x27331847247c51ac142433147717cd0dc5786331c4b25d2427c46f051613091541ea0548ab64b734444e1154896b534d44ca0fd4b652b3c3)) (T.N (T.L 0x1b1a4b3a90aad169c55b17b1a23b22c63864b2c791ec9a8e55a0d422e0ec6b3dace8cb188db714b86bb512954a39a8f) (T.L 0xe6b58142ec988ee148b977a0617a3ac160908e7b69b9a6e3621ffb69e9a6f69bcdaf05a8d))) (T.N (T.N (T.L 0xa403c445272e00ed422504658e0471731e9bc0250c2942f50d924dd6dd26c051f5bc04) (T.L 0xd8246db362d2c3c912906094c1812143709cd4f344b900908866f1c3b6035093d2c58bfd4f454192e310b70264c335a98cc52cd4bca133c4)) (T.N (T.L 0x384a8d15c8b87149c54ea3c58ac31718f22e8d252619207462245b8311878b2339f612890a922a1858e230616830ac8ab18a12c486312e2489852e21ec9224aec60c66892d01f2a71a1de89af18812007ea86) (T.L 0xe175e09d21c9ca1b0cb42a115626ac194870e6485d747ae061279d989b062d2711c91d181f4c7d37a18a9e8205dc27dac10253acc8415328b705b8166806a09f81bc1af32681)))) (T.N (T.N (T.N (T.L 0x27252d7365fe55f9216c8746fb51de21e5586276d5b656791bd45f0a81070a0542bf4848af648b75445299548982539e966f1fd48200fbc7) (T.L 0xb139b058d07d08f66c851b859d08dcabb07766e243de6f3a0713d36d86125058144580fd6d58afe2a109d154984776fddbe52cd522faf7db)) (T.N (T.L 0x78b272bd829c924b92b19a366e19ed1e2d4671e6c58b3862b6d16787c12af47832df8fbe3b120b71ded57b3dec8888bed5602528ffa208227f3dfc8) (T.L 0xe41de156355c8f4b34b43a17be08a7096c28961907b8388c912759c29b09258e355b42970a0ce290611e489230e6225ccfb708b9a88519824a6928d6508541))) (T.N (T.N (T.L 0x250f65b72ecd41d96de58901926f50c3d41081fd42101840e44b19238841fa77d6) (T.L 0x39098d4e1c3d259c968d13e4c525bb53894e2443899e4c860f4d6294ef53d632467d93374c77319805930d628f13d4c452a284)) (T.N (T.L 0xe18348a1b749c772652c8f12be0c5228860316335e1287388cea1c4a2481245384b4cadb761879e763a78180a47c249ac96b1bf0c84832127365b866674cd270212a71a15288f0233c84051a89) (T.L 0x3847b11f61d9c764c5931c9c327053a5f1794a3ad0991dec26e09462a6c3b909847611461d241d24a921648792779c3c179a06425109f6b0ea423ca2107c47931f260c9817b308a7bb089437a32683ba0afc2))))) (T.N (T.N (T.N (T.N (T.L 0x3e47ce34f47fd1cec7fb1ce87fa1ee883f1ffc7) (T.L 0x8d0ab080607d86b8226c06d01a089715ac0a820dc69d02640351a7c09a01a80)) (T.N (T.L 0xad229c8b9219c89b212526d22792bd22a48b72298890206929f214089a22fcb) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0x6c7a40eb4c0933d87de1de473d320447e1ff4c371c647dd1cd471a1de87f51dfc7) (T.L 0x3c4cec273562338c9b323e2447142d858e05a09bc2508ffc30f1b4c3c985b714ed5b578d568f13fc6)) (T.N (T.L 0x4e70390ed259c96d26d899e26f498375f900247f90b72421d4f703d07f43fd0) (T.L 0xb424b55d26cb445c4971aa70fc90ed566c3ed133961838e0a6d0e04e7c4ca417e47f914c4edc37340b842e0511af34129d2f10bc1ef10a81)))) (T.N (T.N (T.N (T.L 0xf92fd8bcd61d8bed1d254792e78c3d63f4b7b3fdcb90046942f1d418ef1efc7) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x398ce61f8bfe2decbfb2de8bfa2f3d87f2ffcb) (T.L 0x360f786270f3612b13a34e9c1983ae1323408d3670779534274cec127057832a0d36b072138c40ed1b7067416e04ec3884c8909904bd19f05bc19a05a81))) (T.N (T.N (T.L 0x392ce49f89fe25ec9fb25e89fa273d27f27fc9) (T.L 0xf827d85cd64c92cd11f09c24bf09024931b3715ec50c4bdc5ca11e85)) (T.N (T.L 0xf927d89cd49d89de24f524267f4902653193748ecb0c67dc9da24e8b) (T.L 0x2b41b906f41a904ec4ae04e84af06e81bf06a81)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x365be43f60d6c3cd29d83de0de439408f4a7e2bf437b39eca45077c3805efc6) (T.L 0x3e40ce5cf40fd00ec0fb00e80fa033d73f03fc0)) (T.N (T.L 0x396ce59f83fe0dec3fb0de83fa0f3d67f0ffc3) (T.L 0x1e5fe03063fc96cd5f7978e35f034205ac2fc0ded12e37b8d7a44bcdef35a82))) (T.N (T.N (T.L 0x3c51cd0ee49233d18367066c57146d859e07a453d0e5c1a925a451d67985370cdd32511c0e1a0ffce) (T.L 0x39051b016010d729c0de036c07901f80fc395914c64dc01901ec01a01e80df01fc0)) (T.N (T.L 0xb41db10d26d2c3ac3171aa333c91ec322c4ce0f393183ce088e1204fbc31ac13e4eac98c32ccc7345b856e0511af3452984a0dbc1cf0da81) (T.L 0x4e70391ec159c76d1ed879e1da018361f910227f91b71c2184f72bcc7f47fd1)))) (T.N (T.N (T.N (T.L 0x2cbce2df86fe19ec6fb19e86fa1b3cb7f1bfc6) (T.L 0xd216b42a70ae421816d82bd0a5c02902f40a90a101b708b80451fbc02a02fc0)) (T.N (T.L 0xac0bc8db808c8d8b04d073836792bc0aa023b57ccdd01c6928f054078a04a81) (T.L 0x2cdce34f8dab08ecdae08e8daf0ae82bf0aa82))) (T.N (T.N (T.L 0xad069c1b905d85de16f41c252a41561531bb704ec60c52981da14e86) (T.L 0x394ce51f87fe1dec7fb1de87fa1f3d47f1ffc7)) (T.N (T.L 0x395ce55f85ab05ec5ae05e85af06e81bf06a81) (T.L 0xac07d87b805d878b0af014256a0102553153750b820c57dc78f08bc2))))) (T.N (T.N (T.N (T.N (T.L 0x361be4df6196cdcd49d8ded15e4d811cf52bd17f4d3719ec61037bc5809afc5) (T.L 0x2d6ce58f96fe58ed6fb58e960a5b3d63f5bfd6)) (T.N (T.L 0x12dbf92fd8b0e656cbec7f36167a22e9de2ce1e6da1e4bcb6e3a97c55f1d4255ac88491cd57b6a21eae31e9a2f6ebccdf2ca99) (T.L 0xc9af60b93a06c3ac3160ba70fd83dc2e6cede0ee4118613639e3a0586821f83bd06a414846dce370c6437b0d128f70cd431a0de83df0dfc3))) (T.N (T.N (T.L 0xb800860cd3518d9b14e0449aad856d15a103d370443d1bf461da6dc56f14e8b8087fc6) (T.L 0x3244ad269c90912e49763f344343460d868351abd265d0a926750a63e989e5433c4)) (T.N (T.L 0xd88de0f362eb09a3516d7cd2ee14b82518b8b33391613890e795e48ec72da0abc24acca827f91e250dcb0c7a894d02f6973a647e20a448140047fd1) (T.L 0xb4ed22c9cef12c39e5e7372289384a212626c1712d8573846c8cc161f1ac245ac17e3eac9be26121c845888b705b817b3d122ae267c17a3ebc99a06e89bf26a89)))) (T.N (T.N (T.N (T.L 0x3e45ce4cf45fd14ec5fb14e85fa173d33f17fc5) (T.L 0x2756b47a71ee474926d87bd1e5c42b58f90a91f459b71cb9645426872a58fd0)) (T.N (T.L 0xe686c5760e633d2e5ad629d80b97b68672f7a179a1e582c2b8cf6856f4b42260cabe2312348258896256dcb7b6e22c227de9b) (T.L 0x390ba163e1b0b2bb1b67ae2ec9b0ce25b60ef1b8322ac74894983b70eb876a1ea87))) (T.N (T.N (T.L 0xe43cd85f843d859803366240586094025097c41081fc42102d96464c2620dc511b3769e011d58) (T.L 0x3e60ed3ee4a235d9cf67262447982d8f9e27a4fbd3e5c9a929a4fd94398fb73edca2576d4a8f13fd0)) (T.N (T.L 0x6c3db09d2386e1272dc9ef13948ef25224bec3ee0fb8284a48b222d1495ce14d33b6e1862da0f6826f0ac250ad1a829ed92e2089d3353cd4b021e99a0222884068a88) (T.L 0x324e27089c11b05718a321498215f34eb84518ede926c2612cb08b2232d4815cf4e6b3dac93e52f8fc48a311b3209816e3db893b51127336bb8f6f3dbc93a53bcfba3ee8a6a3da89))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x6c7a410249094e9c29b09b423d4d0846b0bf53b70a742990ad429f09bc2a509a82) (T.L 0x273f184724fc53ac20244314fb5bcd11e5b863f1c4b66e7947c4ef08161b093542aa08489764e734c45011619853554d46ca13d4e65373c4)) (T.N (T.L 0x1b1b4b4290dad229c85b23b1b67962c93465b65792ac9b8e61f1542390956b45ad04855cd5b720b89bb5d2984a41a91) (T.L 0xc9a760a63446c4582160aa713d84dc2a6cdde133956174b099e34a59bc2df843d13f448c46dcd37106447b11124f710d441a11e84df11fc4))) (T.N (T.N (T.L 0x2b42b90af42a908ec7ae08e87af0ae82bf0aa82) (T.L 0xd8321c536386cec91a909095a9c5214b70ccd5b346ce5890b86179c5cb5b50c3d3858efd5b457193a3123b1a64f7786985c538d4eca1b3c6)) (T.N (T.L 0x384d8d21c8e87209c84e9c25cac3d728f23a8d45b908593182248b83d18a8b2f39e613490d92361888e2f060683cacbab24a14c482314e2509882e2decc2252ec90c6a894d02b2a61a29e8caf24814007aa89) (T.L 0xc965e0cd2289cd4b393a1a121624ac2548a0e6885c7476e091274c9ece3a2d47129259182b4cad37618d9e7e05cc278f8e025facf8421327735cece667c69f9f7ce8eaf3f3ce)))) (T.N (T.N (T.N (T.L 0x16c16705ac15605b815905bc15a059416a05541) (T.L 0x38536c4db0a27552e3093c18f0b8fb25673b7946161c5849539d5684da089718585690321d9d3add5624edc63b8e21d6618ea3)) (T.N (T.L 0xd88db15d835c944b8ab1aa36ae1aed2a2d7672a6c88b406236d2278ac136f4a8339f91be4311fb729ed87b45ecb8887ed86031291fa2c8157f45fcb) (T.L 0x9c4f82e9c30b3d6cdec62e1067a62e1ed10e176da5e4de7123957c45f0b4246f448476dc4260e217ae689436f1028fef11a84))) (T.N (T.N (T.L 0x2d1eb03ed1f4c5bc0d085291ca42a80ef87192ecc32e1cb825168bc7ef1ee872a1ca82) (T.L 0x390c8d589cec614d854b17e4f0617b56895a2463891e4f863b1c5295af56d63e466d93f74f773eec6593cd614a17d4f4536286)) (T.N (T.L 0xd86748d1b709ca72692cbf137e0f5235919748335d128338bce9dc4d616524838534cddb7218a9e723a6817ca4ac251acc6b27f0f847f2147369b896670cd4702d2a61a2128bf02f3cb405da8c) (T.L 0x384ab12b61c9c724c8932b18d3634b43f9656d9ad0d91cec32e0c46362ceb90d84a612061c242924d922248a92731cdc175a09425d09e2b3aa433c9e10ac47531ee664dcd2e0d999bb0f6992f0e28eba0ca83))))) (T.N (T.N (T.N (T.N (T.L 0x2cfce3dac7ab1db87ae1dbc7af1ee876a1ea87) (T.L 0x8d0ab070607d86b81e6c06d01a079715ac0a81cdc69d02640351a7c09a01a80)) (T.N (T.L 0x4b2eb47061e9c7b91e6c78e62f476b59ac8a91edc76e2bb8a7a4a7c79a1da88) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0x2d546d6272a1d54e4684d0b38862747371ced5449c462378bce39c4c184de603865248db2f2ced46a062bd56044c4321229d263193b39dd7e010c06) (T.L 0x3d0bec26e4d234118c3246244714ad858e05a09bc25091a934f1f4c44985b714ed9254cd5b8f13fc6)) (T.N (T.L 0x4e84392ed259c96d26d899e26f494271f8b0237f8bb7242227a2ebcb7f2ffcb) (T.L 0xb424b596358b44ac2d71ea70fc92ec566c3ed1339b184135a6d0e050bc54a413e6eacd8c56dc37348b842e0511ef3492a22f10bc1ef10a81)))) (T.N (T.N (T.N (T.L 0xad229c8b921d8ace25258792a78ebd22a48b72298890046984a25413cf24fc9) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x396ce59f8aab21ecaae21e8aaf22e88bf22a88) (T.L 0xac229c1b820c969b06f08c25aa080259320b705b810c5a9819f05bc1))) (T.N (T.N (T.L 0x394ce51f89fe25ec9fb25e89fa273d47f27fc9) (T.L 0xf827d85cd70c94cd11f09c253f09025131f3715ec50c53dc5ca11e85)) (T.N (T.L 0xf927d89cd51d898b20f54c273f49027131d3750b880c73dc98f20bc8) (T.L 0x2b41b906f41a904ec4ae04e84af06e81bf06a81)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3e45ce3cf45fd14ec5fb14e85fa173cf3f17fc5) (T.L 0xc912b4806029c8b9233448e62f48161cf8aa922dc82e63b983a63284cf10fca)) (T.N (T.L 0x4e4eb08064bc96b8233938e7af08421cf93a821ed46e27b897a51bc9ef26fc9) (T.L 0x399ce65f8bab21ecbae21e8baf22e88bf22a88))) (T.N (T.N (T.L 0x1b17e0aa717d85cd3b7857915f0a4211f85fc28dc519177453514685df15fc5) (T.L 0x398ce61f8afe29ecafb29e8afa2b3d87f2bfca)) (T.N (T.L 0x4e7bd0a0e7b70a2344d182c46c91e845a077e53f942846cd1702d3def02d0157f53fd4) (T.L 0x4b2fe4aa72bd8acd6378a8e45f14834dac7fd29cd42e47b917a5b68adf29a87)))) (T.N (T.N (T.N (T.L 0xf9269c2b835d89ed149077925241bc37f49260a982e0121412f15413ef16fc5) (T.L 0x2cd8b34acdab34b8dae34bcd0a3628d2a36a8d)) (T.N (T.L 0x4e742c6ec2d9d26d4ad929e49a084245f89021ff89734421c7a242867f27fc9) (T.L 0xb149b152729396ac4d712a34fc93dc4a6c38b1e2cc615cb066d0fa1ebc54ac72b32acc8c7c980734db8b2e1d11af34ce9c8f1cbc78a1ca87))) (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0xb41a3508d02906a71c84e3151d15892fb0e4672243de7339b342535c86130548139ac4a91d59bfe6e453c4249847772987e52ad476f2bbca)) (T.N (T.L 0xac1fc91b81cc91ce26f07c246a0702472117b4cec90847cd14a24e89) (T.L 0x2d1ce44f91ab1ced1ae1ce91af1ee87bf1ea87))))) (T.N (T.N (T.N (T.N (T.L 0x3606b43f6056c3b90d9c3de05b439416f437e06a433705ec120137c1803dfc1) (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8)) (T.N (T.L 0x38dce35ac3ab0db83ae0dbc3af0ee836a0ea83) (T.L 0x4e2eb03a3369c0b80e6c06d01a038325ac0a80edc09d02640b5027c09a01a80))) (T.N (T.N (T.L 0x3e41ce30f41fd04ec1fb04e81fa073cc3f07fc1) (T.L 0x4e28247f24bc8ccd1f38a8e38f479710f8afd1cece6e13b843a39bc4ef12fc4)) (T.N (T.L 0x4e27e07a31fc87cd333898e34f4c832cf89fc1cdcc2e37b8d3a353c9cf24fc9) (T.L 0x2b40b902f40a900ec7ae00e87af02e80bf02a80)))) (T.N (T.N (T.N (T.L 0x2c6ce18f86fe18ec6fb18e860a1b3c63f1bfc6) (T.L 0x9308245f21a2456d1f2d129145842b20f84a91764a7b28b8845133c42a20fc4)) (T.N (T.L 0xac168c5b8148c5de3cd042c1678cbc16a05b316885d01068c6f25404ef26fc9) (T.L 0x2c58b14ac5ab14b85ae14bc50a162852a16a85))) (T.N (T.N (T.L 0xad0a9c2b9099c2ed0524d6d0a78dbd0aa42b70a982e00468d2f05409ef06fc1) (T.L 0x391ce45f84fe11ec4fb11e84fa133d17f13fc4)) (T.N (T.L 0x390ce41ac2ab09b82ae09bc2af0ae826a0aa82) (T.L 0xac0bd84b809d84de11a024242a0202413107324b800c43dc4da10bc0)))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x3633e45f6156c5cd31d85de15e45d419f067e27f453b2dec92013bc4401efc4) (T.L 0x38dce35f86fe19ec6fb19e86fa1b3cd7f1bfc6)) (T.N (T.L 0x38cce31f85fe15ec5fb15e85fa173cc7f17fc5) (T.L 0x2d03e05a707d81cd37b407905f059702f40fc14dc12e03b803504bc0ef02fc0))) (T.N (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0xc907e09a327c89cd2b3418e34f4a1618f86fc24ecd2e37b8d3a37281cf04fc6)) (T.N (T.L 0x384d4b16b0af82a8cace172c58e30f85fc2808ac828dcb2e30ec54a14e85cf14fc5) (T.L 0x3e41ce28f41fd04ec1fb04e81fa073ca3f07fc1)))) (T.N (T.N (T.N (T.L 0x2c78b1df84fe11ec4fb11e84fa122877f13fc4) (T.L 0x930be04a31ee076d2ac877c125c66b19f8dfc1064fb31db86651b3c06a1afc6)) (T.N (T.L 0xf913d84b821d84de1124b791278bbc23f44b323dc4900c68bda11403df12fc5) (T.L 0x3e408b20f40fd00ec0fb00e80fa022883f03fc0))) (T.N (T.N (T.L 0xad0a9c2b9099c29b0924c6d0a78cbd0aa42b70a982d00068c9f0940e9a08fc4) (T.L 0x38fce3dac3ab0db83ae0dbc3af0ee836a0ea83)) (T.N (T.L 0x38ece39ac2ab09b82ae09bc2af0ae826a0aa82) (T.L 0xac0bd80b8099c3de01a02423aa02023930e3701ec00c3bdc01a01e80))))) (T.N (T.N (T.N (T.N (T.L 0x369ab0606997a6b8191a6de993669419a067e52a063799ed4100b7e64045fd4) (T.L 0x3a9cea5ac6ab19b86ae19bc6af1ae866a1aa86)) (T.N (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90) (T.L 0x4b5ab4606199c69e1a047bd1a0d06b3aa4602409866e3a7c66f39a8e))) (T.N (T.N (T.L 0xa403c455276e00ed4e2534664e0571761aebc02521294ef53d92cdd9dd2ec071f67c05) (T.L 0x3245095fd9d09173577677345346471992bb50b3d5c58dfd5c64da24fdddc5373c5)) (T.N (T.L 0x384c8d1dc8d871c9c74eb7c5bac5571bf2368d5526c85a746e247b8551898b2b3a0613090c92321878e2b062e854acaab20a15c48a315e2549872e29ecb2256ec80c72895d0272ac1a25e8baf208150082a88) (T.L 0xc969e0bd2249cc1b10b42a11d62bac214890e7085e747ee08127dd9b9b062d5712525a18274c9d37e18c9e8605ec281ac10263ad5841d32db705b8166846a19f85bc1af56681)))) (T.N (T.N (T.N (T.L 0x272c6e5c6ba851f9296ca2147b54de29e59862f6d9b666794bd51f0c81060d15433f4a48a364ab764455996489bb00de996f268032013bc9) (T.L 0x6c274928715c938d0fd0aad0c854b867712ec244926716243b90c90f242d859797124e8e0e391941e054681e5c5d97312e9d352132e0eedae535d4c)) (T.N (T.L 0xd8a1b16d831c954b96b1ca372e1ced262d867266c78b3c6286d1e789c132f498335f92be3f121b724ee57b49eca8893ee5602d292fa288167f49fca) (T.L 0xe425e251ba1c924b38b44a17fe0aa7096c2896d909b83c8cb12799c29b0925bdba1b42970a0cf290611f489630f622dcd2b709b9688619821aa128e6508541))) (T.N (T.N (T.L 0xe15cda7094fd9998033532405e6e940351c3d4d081fd4e104d17064a3728de7447664be014c13) (T.L 0x87134993677c53f84d79c314fb579b01c5986134d9c7bd241bd5cf55d673093014ff13c49c76a377446011619a33591e9a9f03d5c4532680)) (T.N (T.L 0xd86b48c1b789c972712caf133e15523191a316f35f128b38aceb5c4c616924738574ccdb7a1899e7a3ac8184a49c255acb6b23f1584872157371b886678cd570292ac1a1d28af02b3ca4061a8b) (T.L 0x3849b12761e9c7a4c793249c427053aaf9696daad0991eec2ee0b46326c4b909849611c61e242524c921e489927b9c4c17da0842610a06b12a423cb6109c47d32026109813b5599abb089443a56684ba0afc2)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3e42ce48f42fd08ec2fb08e82fa0b3d23f0bfc2) (T.L 0x8d00356060c2d1cd5a2408e45f121610f86fc48ed12e47b913a463c08a00fc6)) (T.N (T.L 0xd482d0cd49192de48f52425bf5202593163b41ec90c5bed06f15289) (T.L 0x2b40b900a40a900b80ae00bc0af02e802a02a80))) (T.N (T.N (T.L 0x1b0be06a70bd82cd437827909f064209f82fc18dc2190b7423508682df09fc2) (T.L 0x391ce45f86fe19ec6fb19e86fa1b3d17f1bfc6)) (T.N (T.L 0xc62d49a0e43706cd3c8cace40d11b22a3856813f0e8c3788ab328b85ae20bc58f22bc83f43fd0) (T.L 0xe591e6ab46f91a9c6de1b6c68e29ac4fd180904c60dd12e29b84da19bc4df19a84)))) (T.N (T.N (T.N (T.L 0xf9169c1b81dd85ed089047916789bc1ff452606981e0086902f09403ef0afc2) (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87)) (T.N (T.L 0x393ce4df85fe15ec5fb15e85fa173d37f17fc5) (T.L 0xf817c93cd50c938b11f05424ff05024d313734cb840c4fcd38f10bc4))) (T.N (T.N (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81) (T.L 0xd216b43a70ee431816d83bd0e5c66b19f91a90f105b70db86651a6836a1afc6)) (T.N (T.L 0xe419b037257e0dac0fc8a5e2fb0db80cc8ace178cd680ea03c33af978431cd5f32b40b4a173c5bf5c008) (T.L 0x2cace29ac3ab0db83ae0dbc3af0ee836a0ea83))))) (T.N (T.N (T.N (T.N (T.L 0x36a7e50f6416d0cd55d90de41e508120f557e57f503b89ed5100b7d080a9fd5) (T.L 0x2d9ce64f99fe64ed9fb64e990a673d93f67fd9)) (T.N (T.L 0x13a9098a9c90ea7b62b8204ab8b8f3a91cae1a27c610983ea6a08822312b8c798882689cd87a6f3e93fa7fe9) (T.L 0x38621b196090dae9c5de1b6c67919f86fca40a94ca4dc61919ec61a19e86df19fc6))) (T.N (T.N (T.L 0xa403c47527ee00cd422544640e07717e1adbc025252950f50d93cdd0dd3ec091a43c07) (T.L 0xd83f4a493b4d92c91e90aa700854642e60bdc3c4a41273347b901c50243862d716c610cb1ed80942e0543d4858cc44212d194a314b700cdcc549d5d)) (T.N (T.L 0x3851d896c6e4e913aca35d6da74762ce61449111832189c199acb7e3c05dab2b1267349b8b7b3eecaa25f40d6f2d69aaf288176a2c023) (T.L 0x2c49d869b0b783f48dd2849d17290d842d0961a52369c1ad1579d646a251128585a242524cd3374e18645b41682ef0a42930a3291409b4c9132c7392741cc8d9a51a976ae1a32bc5)))) (T.N (T.N (T.N (T.L 0x2d6ce58f96fe58ed6fb58e960a5b3d63f5bfd6) (T.L 0x2763e16a70f3676d62d833d9e5c72b65ac3fc5a10bb70e743654a683950da83)) (T.N (T.L 0xd8a9b18d845c974ba2b1ea37ae1eed362db67366c98b4c62a6d2678d8132f4d8348acbbe4f125b734ee42e2dece889fee4603cbcbfa388182a2dfce) (T.L 0x27196ea0e9fb24b9308e4ce9ce24b619b46bc92a4c4828986b719b865909bc62f056823f9ffe7))) (T.N (T.N (T.L 0x39b4da4ad2e9cb9802e4b2405e6d940351ebd2d081a92e104d17864e373adcb447e64fe01cc05) (T.L 0x5272b43dc73357467ee4371731ef8e1cf6f3d7f59efc5076637bcddf73723c76f03d5ebf0ea83)) (T.N (T.L 0x325af85c3a48937361129b38eceb33a424307264924e17863705d7c79aca3e92acbbe2f217b349cde6e29126335eb8b70386a01a25bcaaf2ee8bbf2ea8b) (T.L 0x9c43916b0bf29224cb83ee0b32937a69b11b44683da0abc2f0a46b12a0b0292a423c9210dc485323733898426073243390324f3909441f99a84))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x3607e0bf6057a0cd58c8bde04e0bc11df127e07f0b3705ec120137c1806dfc1) (T.L 0x2cbce2cf8bfe2cecbfb2ce8b0a2f3cb3f2ffcb)) (T.N (T.L 0x13a0f937d830e5bb06cd4d9cd8b5b3966d36d8dbc190993e5bf43c31f1188c45cc7e636dcd3a5b3d63f5bfd6) (T.L 0x360d4b1eb440d629c4ce1f2c78e68f87fc580964c81ed06e18ec76f18e87ef1afc6))) (T.N (T.N (T.L 0x3e41ce50f41fd04ec1fb04e81fa073d43f07fc1) (T.L 0x4e3be47a71fd87cd6b7878e29f0d9714f8efd1dccd6e17b857a49bc5ef16fc5)) (T.N (T.L 0xe415e077243e4cf81fd8d5e37343cd51d8dde371c37c1ff07c346f9e8411cd0f7374031f777cdbf7801a) (T.L 0x39ace69f87fe1dec7fb1de87fa1f3da7f1ffc7)))) (T.N (T.N (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x272fe46f61b3596d2f1d93d660c32b2cf85fd1920d7b38b8b45173c52a2cfc5)) (T.N (T.L 0x324d2d37604d2152dfac468d10b57b5d670f793493525b4d4f4c5bd76f43831d086be0921c8c1ecc72636dc33b551182240e95) (T.L 0x399ce65f86fe19ec6fb19e86fa1b3d97f1bfc6))) (T.N (T.N (T.L 0xf817c8acd54c8aed04d0638292407c17f05733bccae0061402f05406ef06fc1) (T.L 0x2cace29f85fe15ec5fb15e85fa173ca7f17fc5)) (T.N (T.L 0x139ff417c890e57705cd6d18d32433954d36c99bc1e0d93e57f09c3432198c3dcc6e264dcd4a7b3d53f57fd5) (T.L 0x3244c610d841b1171ba30949b2133344cd85184de5f7a1610cb02b20b2c98130f446b1cf863e26f87c46e31eb308dc46e1cec63b2511b775fb87da14e863a277c5ba1f3c96a1cfc6))))) (T.N (T.N (T.N (T.N (T.L 0x361eb48a7096c8b9219c89b09b489426f486b0aa48b709b8220366828095a82) (T.L 0x3a7ce9dac9ab25b89ae25bc9af26e896a26a89)) (T.N (T.L 0x3a4ce91ac8ab21b88ae21bc8af22e886a22a88) (T.L 0x4b56b08a7159c99e2604a68210a46b4aa0802909896e4a7c96f49a92))) (T.N (T.N (T.L 0x2b42b90af42a908ec7ae08e87af0ae82bf0aa82) (T.L 0x7ae095bd9b5e6f356766f79b3464719861b50f3d58591fd58651a61bddbc5477db)) (T.N (T.L 0x38508d29c9187289ca4eac25cad3572df2469cd5ba591f318224ab93518c9b3739e6140910924218a9e37060e934aceab2da4dc482321e63498a2e39ecf6636ecb0c6a98dd0332aa1a31e8faf2c821007aa8b) (T.L 0xe435e0fd2309d01b113a2a129629ac2d48cad1590d315ee0b1274c9ede12e45713091c18334ccd3761909e7e05cc279f840263ac5842932b3711ec4667c69f9f7de84af177c4)))) (T.N (T.N (T.N (T.L 0x16c16705ac15605b815905bc15a059416a05541) (T.L 0x6c334949365c9cc91bd0e5b01919b85f714ec3049446173466700913243d8597969252cb19b40942b06c682908ad96b12c9d4531c6e01dc6e545d50)) (T.N (T.L 0xd899b15c934d8d4b8c24d0636e57ed326d767326ca8b4c6266d2a78cc142f4c8345f94be4f11fb730ee37b51ece888bee3d035294fa388157f51fce) (T.L 0xe431e231b99c944b48b44a15fe0ea70d6c5985d90cb84c48d1271d85ed11857db99e4516160d3bd1211d488e313623dcd4260db958861dc51a992927516544))) (T.N (T.N (T.L 0x2d1eb03ed1f4c6bc0d086291ca42a80ef87193acc32e1cb825168bc7ef1ee872a1ca82) (T.L 0x8713186366fc59f8342437467b56890dc5986131c6c7ba7a1bd59f0dd66b09d5437f0dc494768376c45e11619a13588d468f0fd5a4542283)) (T.N (T.L 0xe17f4901b709cc72692cef143e4d524085f748335d128378dceadc50247d24a79374d0db7218c9e723aa817ca4cc289acf6b2ff4d847d3287369b8b6671dcd70392aa1a2b68df03b7cd4061a8f) (T.L 0x384cb13361c9c724ca93309c43640b43f435497ad0d91cdc36e0f46426c4b90d84c612861c2431250922a48c92739c4c175a0b426109e6b12a433cae10cc47531e2612dc42e0c8aabb0c9442f0e684ba0ca83)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x2ce8b38aceab38b8eae38bce0a3a28e2a3aa8e) (T.L 0x2706b0e06088ce8e0f04abc3a0ce2906a0e562d88e26063c32504a81)) (T.N (T.L 0x368036006817a0cd811a0de81360c12cf606b37f603781b8d102f7e0808da8d) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83))) (T.N (T.N (T.L 0xc92a4da36286ca1e9e90809442d3646b34acd47796ce4585e926b1cacb4750c3d2a046fd47654192a31d3b47766661fde6e01ac061f9f7d6) (T.L 0xb698da7496725a84ff14571652596c0dc599da9b018543429e4c8e1af5a9701ac0014764cb768455049ed48a521680)) (T.N (T.L 0xc94f48b2725c994b2bc4b585eb08522c395645ee08ce2a2cf712d253182d365d32f6db862679b8e3f0588174a49bc210a82b3dac74ca1ed46e1d99b702869b9f6dbc7f02abcf203f3ca) (T.L 0xe125c8a2710d8b3917e14ac3d725f22a9c45b5c853317334bb83d18b9b12e426124909492ce0a92279c4c173a0f681d095833dac40172a45a908a0fc47230f2612dc43b1488fbb083152510e855a5e684ba0afc2)))) (T.N (T.N (T.N (T.L 0xc9592df0d842df9807361240925694075123d85081fd86105d95674a261cedf446a64a9004c04) (T.L 0x8717186366be1ff824244318735a9b04e1f86171c6c7a52413d69f09161b09b5427f09487c763376844f11508963548d469f04152652e681)) (T.N (T.L 0xe42ce5f1b7dc924b35394a163e49f6242c7986190bcd6c8cc12762e68b1d858db7e3906b570922b1f228488f2126231cd27b55b908866ed51a7d28dba55a90) (T.L 0xd87f6094b8eb15a3542e3b85770967159cbde766c5187cb07e715b45c126f0a16085847e4b11b26149823b8ded23b1222666149451a092927f48fc4))) (T.N (T.N (T.L 0xa403c465292e00ed462514658e0634931e7bc0250c2946f511d98dd6dd56d471f5bc06) (T.L 0xb41e35e8d0a90706908513158c4fdc9fb4c4692245cd1ae403459364866b5158144acbfd91598a90210ad15798c7793de4e530d62ca1b3c6)) (T.N (T.L 0x9c77249c624d891e713a65c616d3215f349b8311898b2b38f187490b4d7249dc7270626831a0842660de2b2aac7842f21e8c7b9933724ecf664eec7d0276933a507dcaf1c81e003ea87) (T.L 0x3489d2709cb1b13c49584eb075e61913b81c49c323f784b915c49614c609383f4c9d37218b9e75e44816ef07c23ca42a81c08feb17109846f20fb328dc42e0889435127dd1a10bc2df10a85))))) (T.N (T.N (T.N (T.N (T.L 0x3e44ce40f44fd10ec4fb10e84fa133d03f13fc4) (T.L 0xc90c24ba333c90cd2f3438e50f4b9729f93fd2ced42e53b943a53283cf0dfd3)) (T.N (T.L 0xf82fc8bcd40c8bce2124f382e78f3d43f0b3743ccbd01468f6f1d405ef1efc7) (T.L 0x2cbce2cf8bfe2cecbfb2ce8b0a2f3cb3f2ffcb))) (T.N (T.N (T.L 0x6c4a40eb48f923d84de11e443d4a0427e13f483710644dd10d441a11e84f511fc4) (T.L 0x60c394dc23349126f394344a1968e08a4abd28595fc147552659ccf370e3c26f001543f53fd4)) (T.N (T.L 0x392ce49f88fe21ec8fb21e88fa233d27f23fc8) (T.L 0x2d0be08523bc92cd53b428e29f088336f42fc20dd42e0bb823a58bc2ef0afc2)))) (T.N (T.N (T.N (T.L 0xf91e9c1cd45d87ed11c4a791e7923d47f472606981d0086922f1140def12fc4) (T.L 0xc6081820e4f707cd5c8cfce4dc4db23d242bd2ff578c1788fb33db94ae4d28225001403f4ffd3)) (T.N (T.L 0x391ce45f87fe1dec7fb1de87fa1f3d17f1ffc7) (T.L 0xf81fd82cd4cc91de09f07c247f07024531a3709ec20c47dc21a09e82))) (T.N (T.N (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81) (T.L 0x6c17492870dc8ec908257a701908744b712ec14492675b342b901c47241984d3460607cb0ad80d43a051bc165d6c41e1119d7130eb700ccc254d159)) (T.N (T.L 0xf82bc8acd3cc8ace1cf4fc22bf0a022b20a7b34ec7082bcca4a1ce87) (T.L 0x3e42ce28f42fd08ec2fb08e82fa0b3ca3f0bfc2)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x361fe4ba7096cbcd79d8b9b09e4bc134f5e6b0bf4bb709b821006682807da82) (T.L 0x2d3ce4cf93fe4ced3fb4ce930a4f3d33f4ffd3)) (T.N (T.L 0x39ece79f8bfe2decbfb2de8bfa2f3de7f2ffcb) (T.L 0x1b17e0ba713d85cd837857915f0b9711f85fc2cdc519177453514685df15fc5))) (T.N (T.N (T.L 0x2b42b90af42a908ec7ae08e87af0ae82bf0aa82) (T.L 0xc93749a9354d8dc91a84ea7019156426609cd3449a6773346b901c4b2431855386060bcb1ad8094260613d3458dc42e1211936318b700cd4c535163)) (T.N (T.L 0x787324a63712cbac45723a3442e1cd2a2ccce2f399185ce0d8e320573d29ac93e66ace8c44dca7b55b956e25123fb55e954a2dbc9cf2da89) (T.L 0x1e156c25c8b6355c9aad117a3ec56e0e2386c9568260d6426aa0e0238f0b482dccb6256cd5b339b9c4a71bdc2f12bc4)))) (T.N (T.N (T.N (T.L 0x2d0ce40f90fe40ed0fb40e900a433d03f43fd0) (T.L 0x9323e10a70735c6d4ad813d725c62b4dac1fc42109b70674165366819505a81)) (T.N (T.L 0xd87db126c35c914b76b54a752e54ed2a6d4672b7988b3c61f4d6278ae952f4a8334ac9be3f11fb728eda2e25ecc8873edae048bc9fa308122a25fcc) (T.L 0x27156df0e73b0bb83c8dace70e1ab615b45bc2ff0c4838985b715b855911bc57a116843f73fdc))) (T.N (T.N (T.L 0x2d1eb01ed1f8c6bc06046291ca42a806f871932cc12e1cb825958bc7ef1ee872a1ca82) (T.L 0x2b41b906f41a904b83ae04bc3af06e81bf06a81)) (T.N (T.L 0x39ace69ac8ab21b88ae21bc8af22e886a22a88) (T.L 0x34943912b08f26b714cd8ee08326b79b8b3638d3d8ef16682309a2b36a08026bf443c6a10a48893197331896b35b31a336831af36b6971f6ca8d))))) (T.N (T.N (T.N (T.N (T.L 0x2cfce3cf8fab2cecfae2ce8faf2ee8bbf2ea8b) (T.L 0xc907e48060bd88b82e6c06d02f0b1611ac0fd22ccb9d026403a8e7c09a01a80)) (T.N (T.L 0x1e83e080647c95cd837a08e69f084211ac3fc21ed26e4bb927a49bd2ef49a83) (T.L 0x3a5ce95f88fe21ec8fb21e88fa233e57f23fc8))) (T.N (T.N (T.L 0xc9146d99354d851ea3d0a0b399156412604cd1449e460f786ce39c482425855715d243db1b2ce94120693d15081c422129191631c7b19ddbd005d46) (T.L 0x360639231813606906f41960606056c4dc19188de052563415e4a4904f486b1df81541b64a372110304a0d5df529684)) (T.N (T.L 0x1e156c11c8863552d95e617a6ec5735823a6c9568120d6427bf0a025cf084821cc86256cd5735db994a652834a16bcd) (T.L 0x7864b5c63652c8ad1d726a71c2e9ed1e6c7ce2339d1844e059e1e051bd1dac47e2bf8a8c36dc77b55b956e11126fb55e954a21bc4cf21a84)))) (T.N (T.N (T.N (T.L 0xad0e9c3b90cc908b2c904384278ebd0ea43b70e983e00469a8f2d4028a2ca8b) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x3622f824399ed9ae0c1273791ce9f399341c71c181cb0cb69b0477c25f8d3e66ac3be0e30cb32accc7b3511c2232b8360086989f6128daf0ee83bf0ea83) (T.L 0x361f7885b1a4b90247061fc999846e192349187324b79c384b1c7e86705f831508d2b1311f8c48dc73b79b882e11ec98864892ee206878f10bc48a10a84))) (T.N (T.N (T.L 0x529039b980b34d671b39b347ad869e1ba46290c598fc1c758e6189837b467c68f3815b3f6ffdb) (T.L 0x7844e491e77c4da709906314cc4d981bb06670a6c19b0b3a2240db4286070538139ac1a909582fe1e105840c981660a982c526d429f0a682)) (T.N (T.L 0x18d64e86b020b67707b82ae02327b7988b16385682af0a680b09e2b16a02027bf8d3c7a114c48931d7327991b74731e337831efb676911f60a85) (T.L 0x39ece79ac2ab09b82ae09bc2af0ae826a0aa82)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3607e44f6056c4cd35d84de05e44810cf4d7e07f443705ec110137c1804dfc1) (T.L 0x2ccce30f8cfe30eccfb30e8c0a333cc3f33fcc)) (T.N (T.L 0x2cdce35f84fe11ec4fb11e84fa133cd7f13fc4) (T.L 0x4b1fe040b38190cd422c38e55f048314ac3fc11ece6e3bb8e7a3a3c38a0ca83))) (T.N (T.N (T.L 0x3e41ce44f41fd04ec1fb04e81fa073d13f07fc1) (T.L 0x1e56b43a71e9c3b90f7878e42f439719ac2a90edc36e1bb863a41bc6ef19a82)) (T.N (T.L 0x4b12b03a32fc8bb80f3848e52f03833cf84a80dcce6e23b884a51284cf10fc4) (T.L 0x2cbce2df87ab0dec7ae0de87af0ee83bf0ea83)))) (T.N (T.N (T.N (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca) (T.L 0x272c249f22a249490f2d329245832b30ac2a9246533b4cb8c451a2822a30a82)) (T.N (T.L 0xac268c9b8248c9ce209022c26791bc26a09b326889d0186916f11406ef12fc4) (T.L 0x2c98b24ac9ab24b89ae24bc90a262892a26a89))) (T.N (T.N (T.L 0xac0bd88b809d88ed04d0e7921240bc0aa02374bdc8e0061402f05405ef06fc1) (T.L 0x393ce4df86ab09ec6ae09e86af0ae82bf0aa82)) (T.N (T.L 0x392ce49f88fe21ec8fb21e88fa233d27f23fc8) (T.L 0xad0a9c2b909d86de1af42424aa420249312b709b830c4a982da19bc3))))) (T.N (T.N (T.N (T.N (T.L 0x361ab47a7096c7b91d9c79b09b47943af476b0aa47b709b8210066824041a82) (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90)) (T.N (T.L 0x3a0ce81ac7ab1db87ae1dbc7af1ee876a1ea87) (T.L 0x18d7390eb07f28370ab82ee07328379d9b3678d682ef0b681d0a06b4ea070283f433c82116c46a311621f98d26073203380320f3836981f74541))) (T.N (T.N (T.L 0x2b42b90af42a908ec6ae08e86af0ae82bf0aa82) (T.L 0xd8321c4726d2c3c91690909569c4214b70ccd57345ce5490b86131c3cb5750cbc4a5d9fd574579d663123b17767335a984e566d59ca173c5)) (T.N (T.L 0xb198b4887209c84e97c585c628d35262248b84d18a8b2f39c716124a862238bc17ba1329220d32b2c058ab24a138c4f8932621ecc224eec9a24f40a1a8f2a47a308138a2c01c) (T.L 0xe169e0cd2289cd1b0cb41a121623ac2548a5e7885a315ae09126dd98de0e2d3712891a182b4cad36e18d9e7605ac270a41025fad38421325370cb81667469d9f74bc1af4f7c3)))) (T.N (T.N (T.N (T.L 0x16c06701ac05601b805901bc05a019406a01540) (T.L 0xd87c6cea43d61152442e1b85b344187f2e1cb1204f97147593b8545ffb8614e3a8728475373c4)) (T.N (T.L 0xd885b14d835c934b7eb56a75ae56ed2a6d6672a6c88b3c6216d2278ac136f4a4239f91be3f11db728edf7b45ecb889fedf6031291fa2c8147f45fcb) (T.L 0xe429e1f1b85c914b38b43a15be0ba7056c1985990ab83c8cc12699c19b05856db85b4197060cf6b0611b487e30f6231cd1b705b94885d9811a8528e6506543))) (T.N (T.N (T.L 0x2d1ab01ed1b4c4bc050842918a42a806f86192ecc12e18b825188bc6ef1ae862a18a82) (T.L 0x390c8d561c3c610d844b13e120613b5589562454964e12860f1c42956f5516786591d8b762334aec55d88d624a101624536285)) (T.N (T.L 0xe17748d1b689ca366d2cbf137e13523485d316335b127b38bce95c4d2475248384f4cddb6a18a9e6a3a48174a4ac24dacc6b27f138477213376db892264cd3702d2a41a2128bf02f3cb405da8c) (T.L 0x384ab12b61a9c6a4c893289c336353a2f159496ad0591aec32e0c46366c3b90584a612061a242924d922248a926b9c3c16da09425d09c6b0ea413c9610ac46d31c260edc33b4c8a4bb049433a4e683ba06fc1))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x3613e47f6116c7cd45d87de11e478118f517e13f473711ec4101f7c48049fc4) (T.L 0x3e43ce48f43fd0cec3fb0ce83fa0f3d23f0ffc3)) (T.N (T.L 0x391ce45f87fe1dec7fb1de87fa1f3d17f1ffc7) (T.L 0x1b0be07a70a9c0cd4a6c06d01f076b3dac0fc1edc09d02640b5027c09a01a80))) (T.N (T.N (T.L 0x3e44ce38f44fd10ec4fb10e84fa133ce3f13fc4) (T.L 0xc90824aa70fd83cd2b342790cf4a9721f83fd28dc3190f743350f282cf09fc3)) (T.N (T.L 0xd3bd8bcd39d8bce1df0d4257f4b02553157b30ec70c57dcb4a1ce87) (T.L 0x2b40b902f40a900ec2ae00e82af02e80bf02a80)))) (T.N (T.N (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x9316b46a71ae466d2ad86bd1a5c3290ef43a91920bb718b834523bc32a0efc3)) (T.N (T.L 0xac1bc8fb818c8fce30d084d5278e681aa063b43ccfd02068e6f1d408ef1efc7) (T.L 0x38fce3dac6ab19b86ae19bc6af1ae866a1aa86))) (T.N (T.N (T.L 0xad169c5b9159c5ed10d0d6d15241bd16a45b716985e00a1412f11410ef12fc4) (T.L 0x393ce4df88fe21ec8fb21e88fa233d37f23fc8)) (T.N (T.L 0x390ce41ac5ab15b85ae15bc5af16e856a16a85) (T.L 0xac17d88b815d88ed09a054242a0502413103b3cb800c43dc82f08bc0))))) (T.N (T.N (T.N (T.N (T.L 0x2b41b906f41a904ed3ae04e93af06e81bf06a81) (T.L 0x4b32b4606029c6b91a2c48e7af461614ac4a91adc62e7bb9e3a7a3c48a10a84)) (T.N (T.L 0x32576c57248d2312e3ad1e9c70b6fb61671f798495cd1c2c1b4cc6856f4742160c6be0f11c48158856256dc73b6e2246664e9b) (T.L 0x2707d2209cdf1202c65b2f718981c498125a2c67120620792ec8ac122f03c26cac67e3eac6be1921a4c8acca3770b867b3d118ae1a3c67a3ebc68a1ae86bf1aa86))) (T.N (T.N (T.L 0x4e5eb0406069c1b8126c16d06f041625ac1a812dc19d06641b5067c19a05a81) (T.L 0x270a631d8d8a10c2405e9371a982849a235b38b71246224d92c87d421f084280f8b7e32ac4be112184c82cc73b70ecb7b3111aae1128b7a32bc4cf2ee84bf12a84)) (T.N (T.L 0x1b05c65cd97f923d887475d0c891f70cb8391974667799de862c3c7863836839a05bc44de1375ecd16e2ac034a887d7a00ca83) (T.L 0x3608c62cd8b1b2d608a30d4a0215b708b82918bde766cd611cb03b20f2d4815af0a6b38a403e52f8e488931ab30cdcb6e38b803b511207777b8eda30bc03a537ccba3ae916a38a80)))) (T.N (T.N (T.N (T.L 0xac4a9c2b8488d28b409052c4a793bc4aa12260a982900069b8f4140a8a40a81) (T.L 0x2d28b48ad2ab48b92ae48bd20a4a2922a4aa92)) (T.N (T.L 0x9d9f91fd870b296c7ec3f358675e2dade1cd0d6d5de47db5e39a6818f584255ac38475cd53761104ae68e9a9f5c28adf1da9b) (T.L 0xb15f60727312ce093560706369c0dc1e6cb9b033952420e0a9e2e048680dac03e57f958c6adcbb7027406e0111fa602d409f01bc09a01a80))) (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0xad169c5b915d8ede3af45c266a455635321b715b840c669856f31bc4)) (T.N (T.L 0xe431e0e3667d0dac17d975e5f347b815d97de5f1c7bc16a058246fa2842cdd9f75f4071f877d72a2401a) (T.L 0x2b40b902f40a901eceae01e8eaf02e80bf02a80)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80) (T.L 0xc91425506042e1cd573458e84f559719f95fd54ee12e87ba13a87285cf15fd5)) (T.N (T.L 0x3257ad242df9896e1c8b9379d186e39f833108d7b65b997b3e222fb65e996f6528ffa29fcf) (T.L 0x1b194b36909f82a9c15b07b19237e6c13458b1f792ed846d11f0f970508f6b11acd483edc4b705b8166049444a36543))) (T.N (T.N (T.L 0x6c7a40eb4e0943d87de1de473d410857e1ff50371c647dd1cd471a1de87f51dfc7) (T.L 0x384e8d521c3c614d854b17e100617b548952246189ce10860f1c52952f54d6724671da775c3342ec65d70d624a17d5c452e286)) (T.N (T.L 0xc95b48b2725c9c4b2bc4b586be12522c398646b35ece2a2ce712d256182ce12d32f6dd862679d8e3b05b8180a497c730922b39ac8c849cdc6e2199d702869d9f75bc8f02abce203b3ca) (T.L 0xe125c8a270cd8b4ea7e5aac39726f22a9c35b68856317b34bb83918b9b0ee416124909492ce0a92279c3c17ba0e68210988339ac3017aad2a904a0ec47a30e260edc33b4888ebb04318250ce925a6a683ba06fc1)))) (T.N (T.N (T.N (T.L 0x9300251a70b3516d3ed823d450809701ac0fd47657260a74010126809501a80) (T.L 0x63431847247c51f8242433147b55cd0ce2392631c4b25d2417c45f09161b0915427f09488f64c734444e11659852534d46ca0fd4c652f3c3)) (T.N (T.L 0x12d9f927d890b216c9ed5ee0d675e2e88b20d1a6d5de49db5e38f7c4df0c424cac84889cd3b33621cae61e986f3c2888a21a8f) (T.L 0x36177861b0f3612b18a363d84985ae1823659cb760f7a038679cbc12705d160508e7e1311d8c6498137106447b10ec388a0899dd106811a11e84df11fc4))) (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0x324c871718336312c3c918e46a420254cd33354cd1b394242a185c70d243cb535183d30f54163359bfd5345819323102614ec6dda5de2c530d4c3597286cf1b3d4)) (T.N (T.L 0x9c83249c624d891e793a45c6d6d6216b349b8491898b2b38e188090b38324a0c727065e848f4942720d22b2aac8842f1258c4b8923724ece224aec8d027696ca9c7deaf20812003aa88) (T.L 0x3489d2789cb1b0fc49585ab085e6d916b82049e323b7838b49c496158609383b4c9d37a18b9e81e438176f08c238a41a82008eeb4b109847720eb328dc32e059a0350e7e01a0cbc1df0ca92))))) (T.N (T.N (T.N (T.N (T.L 0x3e46ce84f46fd18ec6fb18e86fa1b3e13f1bfc6) (T.L 0x4b542550605d9c8e0f04a3d550a17e57f555632ce07b563c34a55fd5)) (T.N (T.L 0x368436106857a1cd851a1de85361c130f616b3bf613785b8e10337e1808da8e) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83))) (T.N (T.N (T.L 0x6c6a4156080947d86de19e463d450867e1bf513718646dd18d461a19e86f519fc6) (T.L 0xb6a8dab498726284ff14571852616c0dc619dc9b006263429e4d9e72f5c9701ac0014764db77045704a2d48a521680)) (T.N (T.L 0xc95b48c2725c9b4b2bc4c5866b0852303976466e08ce2a2cf71312561830e13d3336dd862679d8e3f05a817ca49bc230932b3dac7c84dcdb6e1d99d702869d9f75bc7f02abcf203f3ca) (T.L 0xe125c8a2714d8c4ea7e59ac3d725f22a9c55b64856317b34cb83d18c9b16e4161249094930e0a92279c5c17ba0f681d097833dac5017aacda904a0fc47a30f2616dc57b3488fbb043172515e8d5a66685ba06fc1)))) (T.N (T.N (T.N (T.L 0xf92e9c4cd49d8bed19c54792d2423d4bf4b2612984e01a1422f19423ef1afc6) (T.L 0x273719c724bd0bf824245742f70bcd14e2086371dcc7a92417c49f0942270925427f094880763734844f88608983551e9aca1415465333c5)) (T.N (T.L 0xe430e601b81c944b387a0a16be49f6242c7986990ccd748cd127e2e78b1d85adb823906b5f0942b1f229488f2146235cd47b5db90886eed71a8128eba5da90) (T.L 0xd8836094b8eb17a35c2e3b85f7099b699ccde7e6cc1880b07e73278cc126f0a16045857e5311de6309813b8ded43b16227bba769a1a052947f50fc5))) (T.N (T.N (T.L 0x2b44b910a44a910b84ae10bc4af12e842a12a84) (T.L 0xb41e3538d0690706908513160c4fdca3b4d46922ccde92e40342d36486735178144accfd9159aa90210ac42f98d7793de4e534d621f937e4)) (T.N (T.L 0x9c7f249c624d891e793a75c696d62167349b8351898b2b38f187c90c4d7a49fc7270626835a08426e0d32b2aac784331228c4f8933724ecf224eec7d027696ca987deaf1c813003ea87) (T.L 0x3489d2789cc1b17c49585ab075e69916b81c49e323f7858b4dc496158609383f4c9d37a18c9e7de458176f07c23ca41a81c08feb37109847720fb328dc52e0599f35167df1a14bc1df15a8d))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x3613e46f6116c6b925d86de11e46942af497e13f463711ec410077c48045fc4) (T.L 0xc60c1830e3f706b8248cdce3ce0db2352436826a099d5f88d622464159046816f056813f3ffcf)) (T.N (T.L 0x38ece39f86fe19ec6fb19e86fa1b3ce7f1bfc6) (T.L 0x1b0fe06a70e9c2cd3e6c26d09f064221ac2fc1adc29d0a642b50a7c29a09a82))) (T.N (T.N (T.L 0x3e44ce34f44fd10ec4fb10e84fa133cd3f13fc4) (T.L 0x3243092fc8d090f34b32373433418606925750c3d2e5c7fd2e747a61fccde51f3c3)) (T.N (T.L 0x384f4b1ab07f82e8cbce1b2c68e38f86fc2c08bc82cdcd2e38ec64a18e86cf18fc6) (T.L 0x2b42b90af42a908ec3ae08e83af0ae82bf0aa82)))) (T.N (T.N (T.N (T.L 0x16c06701ac05601b805901bc05a019406a01540) (T.L 0x39069c1b2479315c91091c187f246606461e2411848e112c26485bd5cf47161e0c9be05211191edcb6234dc7734510ebb58e93)) (T.N (T.L 0xac2a8cab8288cade46f0a832aa0a022a30ab329b88082a88a6f19bc8) (T.L 0x2ca8b28acaab28b8aae28bca0a2a28a2a2aa8a))) (T.N (T.N (T.L 0xad169c5b9159c5ed1124e6d1678ebd16a45b716985e00c68e2f11412ef12fc4) (T.L 0x52483939817354124b393344b2d68e0ca4bbd2f587fd1c7503b59ccd37523c34f43d473f4ffd3)) (T.N (T.L 0x392ce49ac5ab15b85ae15bc5af16e856a16a85) (T.L 0xac17c92b814c92ed0da05424aa0502493127348b820c4bcd22f0cbc2))))) (T.N (T.N (T.N (T.N (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80) (T.L 0xc90ab4506129c5b9173428e3ef459729f8ba916dc52e3fb8f3a3f282cf09fcb)) (T.N (T.L 0x4b1eb05a337c8db8173878e3af052b30f87a815ccd6e1bb863a39bc6ef1afc6) (T.L 0x390ce41f88ab15ec8ae15e88af16e85bf16a85))) (T.N (T.N (T.L 0x1b0fe47a70fd83cd3b783790cf4e4209f83fd1cdc3190f743350c683df0dfc3) (T.L 0x2cbce2cf8bfe2cecbfb2ce8b0a2f3cb3f2ffcb)) (T.N (T.L 0x38ece39f87fe1dec7fb1de87fa1f3ce7f1ffc7) (T.L 0x4b23e070b37c8ecd3e2c58e29f078330ac5fc1decd2e2bb8a7a363c58a14a85)))) (T.N (T.N (T.N (T.L 0xf91a9c1b825d869b01c4a7919240bc27f462606981900068e9f014049a01a80) (T.L 0x2c98b24ac9ab24b89ae24bc90a262892a26a89)) (T.N (T.L 0x391ce45f86fe19ec6fb19e86fa1b3d17f1bfc6) (T.L 0xf81bc8ccd48c91ce35f064247f0602453117331b850c47ccc6f21bc5))) (T.N (T.N (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81) (T.L 0xd21ab44a712e444916d84bd105852b2df8fa913106b710b8b754e6842a2efcb)) (T.N (T.L 0xac13c8ab810c8ace19a04c22aa04022b20a7b30ec6082bcca4a18e86) (T.L 0x2cace29ac4ab11b84ae11bc4af12e846a12a84)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3e43ce48f43fd0cec3fb0ce83fa0ee843f0ffc3) (T.L 0xc90ab04061bd8cb8126c06d01a041621ac0a810ee39d026403a8e7c09a01a80)) (T.N (T.L 0x31944e9eb44a713b49b926e4467122c59b26789e926f49bd110a56b42a440297f8a691210bc47a31f733b989b7273256610325a6106a64a15a90) (T.L 0x3a5ce95f8cfe31eccfb31e8cfa333e57f33fcc))) (T.N (T.N (T.L 0x6c3a4096080947d83de0de433d450827e0ff51370c643dd0cd431a0de83f50dfc3) (T.L 0x324c3933182360a850f14571606096c8cd3118cde092593429e4e4908f4c6b2df82014764e373110704a0d5ff539688)) (T.N (T.L 0x1e186c21c8c63612dc5e6d7a6ec6335b23a6c9868220d983a7f0e0268f0c4831ccc6262cd87369b9c4a712874a2abd0) (T.L 0x7870b5e63712ccad2d726a72c2e9ed2e6cbce3339f2424e0a9e2e054bd2dac87e3bf8e8c42dcb7b61b986e21126fb61e984a31bc8cf31a88)))) (T.N (T.N (T.N (T.L 0xad1e9c1b91cc93ed0c908384e791bd1ea472606981e00869d2f0d405ef0efc3) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x3622f92439ced9ae0f127b789ce9f39c342c71e182de49b69b04b7c35f903e72ac7be1e30fb33accf7b4111e7726b87601469b9f6d290af1ee87bf1ea87) (T.L 0x36207885b1d4b9024b062fc9c9852e1c235518b325779e38571cbc12706083290902b231208c54dcb3b91b8c2e21ecd8870895ee3068b8f20bc88a20a88))) (T.N (T.N (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81) (T.L 0xb414e4d1e7e905a71885131599058932605671a6c29b1b3a2241db46860a5058145ac2a919586fe2e10a841c982661a986c536d469f1a686)) (T.N (T.L 0x31894e86b060b73349b83ae06329379b8b2a38a6838f4968190a42b2aa060292ac53c92117c48931f733799437273243390324fb736941f6ca8a) (T.L 0x3a4ce91ac6ab19b86ae19bc6af1ae866a1aa86))))) (T.N (T.N (T.N (T.N (T.L 0x367be49f6256c9cd3dd89de25e49c130f4f7e3ff493779ecf451f7c9807dfcf) (T.L 0x3e44ce80f44fd10ec4fb10e84fa133e03f13fc4)) (T.N (T.L 0x39ece79f89fe25ec9fb25e89fa273de7f27fc9) (T.L 0x1b0fe09a70fd83cd83783790df09421df83fc24dc3190f743350c683df0dfc3))) (T.N (T.N (T.L 0xa403c455b52e00cd2624e4624e057952d94bc0251c2938f49d92cdc9dd2dc081a27c05) (T.L 0xd82f49a9350d8c1b13d0ba70084e641e607dc2c49a6773784b901c4924298547158609db12d80941e04e3d3058cc426122193230eb700cd3c531164)) (T.N (T.L 0x787324863712c9ac45724a3442e2cd222cace27399185ce0c8e2a0573d21ac77e2ff8b8c44dc87b51b946e1d124fb51e944a25bc7cf25a87) (T.L 0x1e146c1dc896351c9a5e6d7a4ec5335b238ac94681e0d5426bf0b0258f094825cc96252cd4b705b9c4a71bdc9f06bd1)))) (T.N (T.N (T.N (T.L 0x2d0ce40f90fe40ed0fb40e900a433d03f43fd0) (T.L 0x931be10a70b35c6d4ad823d725c42912f44fc421072608b846533bc42a12fc4)) (T.N (T.L 0xd87db126c31c914b76b53a74ee53ed226d367237988b3461f4d62788e94ef488330ac7be3711fb720eda2e1deca8873eda602cbc7fa288122a1dfca) (T.L 0x270d6df0e73b09b8348dace70e1ab60db43bc27f0a8c2c983b70db83ae71bc32f06bdc3f73fdc))) (T.N (T.N (T.L 0xc950d9aad1a9c69802e462405254940351bbd19081a91a104d95464a372adc6118664be014802) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82)) (T.N (T.L 0x39ace69ac6ab19b86ae19bc6af1ae866a1aa86) (T.L 0x34934e86b06f26bb0bb82ee06326b79b8b3238c682ef0b681b09a2b32a06026bf913c6a108488d3197329895260731a336831af36b6971f6ca8c))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x23604b561e0f923d88b95dd1c982fb49b9259c98b7a6cd9b27788b6276c8e926f497c2b989b725ed86e1ec007a627c9a002fc7) (T.L 0x6c1e4cd8710d8cc917d08a701909b86260dec1c48e460f345b900d116141857715db53cb16d80c122060bc1e0c748561209d2d211b701dc5e52dd4a)) (T.N (T.L 0xc954b55d829c924ba6b47a71ee1bed1e2d6671f79dce7d2553832787c12af47832dacdbe37121b71ded76e35ec8888bed7605dbcdfa208206a35fc8) (T.L 0x1b174b3e907f8229c15b07b1723826c13450b20792ad846d11a0d97060e06b11acf8c82dc4b705b8166049444a3e542))) (T.N (T.N (T.L 0xc9209c936206c81eabd0c09468d3214f348cd47798ce4490b86271c8cb4750c3d21085fd4745b19223133b47768661a893d015c051fab7d8) (T.L 0xb538d4f1853616850f1457180614241ed4d9dccd0c91f3421e4c4916f532b4df85014764cb77045604a8d62f530281)) (T.N (T.L 0xc95348a271dc9b4b23c4a5867e0c5228396646735ece222d071292541828e12d32b6dd861e79d8e4305a8184a477c330922b41ac6c849cdb6e1999d702069d9f75bc6f022bd020433c8) (T.L 0xe11dc882708d8a390fe59ac41727f2229c25b64854317b34ab84118a9b0ae41611c9074928e08921f9c2c17ba1068190968341ac2017aa43a904a10c47a310260adc23b0c890bb043162508e835a66682ba06fc1)))) (T.N (T.N (T.N (T.L 0xf927d898939d89de25c537926791293bf497b57dc990006a0da25425df26fd5) (T.L 0x870f1843673d09f81c24274277099b00e23860f1c4b255240bc55f07421e0ce541ff07488f64bb354450115d985253de9a9f03d4b652a680)) (T.N (T.L 0xe428e634b5d2e04b35397a16be47f61c2c6986990ab83c8cc12862e88b1985adb563a8422e0cf2b19222489630f6232dd5b33cb97886eed6da5528dba58a97) (T.L 0x3615785a7153612b16a35bd849852e16670d9ca760b7a1385f9c3c11f05d16050907e1311d483498137106447b10ec288a1983dd106811a11e84df11fc4))) (T.N (T.N (T.L 0x27231893627c53ad19796314f349ce1cd2686231c9c7aa79f3d26f468107093014ea46c4987683724462116c899b519e944a1e946100b3c7) (T.L 0xb418e4b8d0690606988513160c50dcab34b469a243de9b393342536686175168145ac5fd4d59afe4e108c424985779bde6c52cd641f9b7e6)) (T.N (T.L 0x9c87247c61cd871e793a85c696d42167347b8311878b23390188490a382e4a1c71f0646830f47426e0d22b22ac6842b1248c4b892371ced0224aec6d01f6944a7c7deaf188120042a86) (T.L 0x3487d2789ca1b0bc475852b065e69914b81849e3243782b90dc47615060738434c7d37a18a9e85e428176f06c240a41a818090eb0f1078477210b320dc22e059a1350a7e11a08bc1df08a83))))) (T.N (T.N (T.N (T.N (T.L 0x3617e4aa7096cacd6dd8a9b09e4a941cf5b6b0bf4ab709b8210066828071a82) (T.L 0x2d1ce44f91fe44ed1fb44e910a473d13f47fd1)) (T.N (T.L 0x39bce6df8afe29ecafb29e8afa2b3db7f2bfca) (T.L 0x2d13e0a064fc9bcd73b448e85f0a9712f44fc29ed42e13b847a50bc4ef12fc4))) (T.N (T.N (T.L 0x2b42b90af42a908ec5ae08e85af0ae82bf0aa82) (T.L 0xc9334988710d8c1e8684da70084e7463718cd30498461e6c1b901c4a242c61d38552479e06d80d46204e3d30587c42a11d8c26315b700cd2c531d54)) (T.N (T.L 0x786b24827252caac4171fa343c94cd222cbce2b397184ce0c8e2e0533d20f8a3e5eacd8c40dc87350b8e3b2911ff35129d4a28e8acf28fca) (T.L 0x4e84394ec388ce2c3ad846d12f0e8339f940237f94b71021d4f86bd07f53fd4)))) (T.N (T.N (T.N (T.L 0x2cfce3df89fe25ec9fb25e89fa273cf7f27fc9) (T.L 0x931ab47a71ee476d46d87bd1e0c82b44a41a91c660b71cb9165333c42a44a81)) (T.N (T.L 0xac1fd89b81dd89de24e147926796bc1ea073b63dc9d04c696da25413df26fca) (T.L 0x3e44ce68f44fd10ec4fb10e84fa12e873f13fc4))) (T.N (T.N (T.L 0x2d16901ed174c4bc050842914a42a806f851926cc32e14b825978bc5ef16e852a14a82) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2cece39ac6ab19b86ae19bc6af1ae866a1aa86) (T.L 0x34922d0eb06f613712cd7ee06323b7998b3238c3d7ef53681b08e2b32a06023aa433c3a1084879317732f993b74f30e333820ef7136931f64a8c)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81) (T.L 0x6c2b4908715c91c91a908a701917b863710ec284904613346b900d10613d857715db52cb1ad80812205fbc2a0ca485611f9d35211b701dc6e535d4c)) (T.N (T.L 0xc955b12d830d944ba6b4aa72ae1bed2a2d6672b79dce412554d7678ac132f4a8335f90be23120b729ed77b41ecb888bed7e049290af208127f42fc8) (T.L 0x1b174b3a90aac229c25b0bb17237e6c23450b1f7932d856d15f1097090906b15ace4842dc5b709b8266089454a39a85))) (T.N (T.N (T.L 0x6c7a41ab4f0947d87de1de473d450867e1ff51371c647dd1cd471a1de87f51dfc7) (T.L 0xb538d4f186361a84ff1457180618242ed4d9dccd106272420e11491af532b4df86014476bb77045604a8d62f56c282)) (T.N (T.L 0xc95348c2729c9b4b2fc4c586435e5230396646735e8b222cf71312541831366d3336dd862a79d8e3f05a8180a4a7c6f0a22b3cac84cadcdb2e2199db02069d9f74bc8a022bcf203e288) (T.L 0xe129c8bc630d8c3913e59ac3d726a3228cf5b64854317b34cb83d18c8b36e42612890a4930b08922b1ccc17ba0f6825096833cacd017aa44a908a0fc47a30fe23cdcc3b1088fbb08316da64e845a6628dba0afc2)))) (T.N (T.N (T.N (T.L 0xd8e9c3cd8d1a39b05c524d8d2413d8ff63260e983900069f9f054239a05a81) (T.L 0x87131853673e15f828245318fb159b00d2386131c5b255240bc55f0a422b09d542bf0a488f64db35444f115d9862539e9a9f03d4d6532680)) (T.N (T.L 0x12d7f92bd8a0b256caed56e0e67562e88b24d196d55e4adb563907c49f0d4249ac84889cd2b33a21bae59e966f402898a25a90) (T.L 0x36157859b103616b16a35bd859852e1667119cc76177a0385f9c4c12b05d160908f7e1711d8c5c98237146457b14ec588a1984dd146821a15e85df15fc5))) (T.N (T.N (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83) (T.L 0xb424e4d8d0a90906948513160c4fdcab34d4696244de973933461365861b5168145ac6fd4d59afe4e10bd1589867797de5c534d641f977e5)) (T.N (T.L 0x9c8324ac628d8a1e793a85c696d4216734acd9918a8b2f38f188090c38364a0c72b0643d98f4a426e0e12b2eac984332218c879943728ecf6652ec9d02b694ca9c7deaf24821003ea89) (T.L 0x348ad2789cc2d13c4a5852b095e69914b82449e323fb44b911c4a615060a383f4cad37a18c9e823a18176f09c23ca42a82408feb1310a847720f6221cd62e099a03a867e02f10bc2ef10a84))))) (T.N (T.N (T.N (T.N (T.L 0x2cb8b2df88fe21ec8fb21e88fa2228b7f23fc8) (T.L 0x8d03e08522e8cbb82e2408e4df08970ef43fc22ccb2e0fb833a4e3c08a02fc3)) (T.N (T.L 0x36543550b45795cd55195ce1d355c124f553e1ff553b44ec7201bbc64032fc6) (T.L 0x2b40b900a40a900b80ae00bc0af02e802a02a80))) (T.N (T.N (T.L 0x4b23e47a71fd87cd477878e35f098108f88fd1cdd16e13b844a61bc4ef12fc4) (T.L 0x393ce4df89fe25ec9fb25e89fa273d37f27fc9)) (T.N (T.L 0x391ce45f87fe1dec7fb1de87fa1f3d17f1ffc7) (T.L 0x2d0be07a727d89cd4fb428e3df078342f42fc1cdd32e0bb824a68bc2ef0afc2)))) (T.N (T.N (T.N (T.L 0xf91bd86cd39d86ce1184a791a7913d3bf463b53dc6d0086914a11410cf10fc4) (T.L 0x3d06dc1a24c4608496760e2c971431da9e29a08bc20583a930f184811cd87335cd42526d4a4a0bfc3)) (T.N (T.L 0x4e582c6cd1118449132d78e1cf44423df86ab43f8637101197a182867f1bfc6) (T.L 0x36142d25b05d210d82ac428d0f60a24912537921850d144d4b4c42926f059704582be331148c1ecc72626dc1370a2166604d42))) (T.N (T.N (T.L 0x2cdce35f84fe11ec4fb11e84fa133cd7f13fc4) (T.L 0xf813d83b928c8dcd09f04c237f04023720d370dec30837dc3ca09e83)) (T.N (T.L 0xf913d84b829d84de12f0ac23ff44023f20fb328ec6083fdc4da10e86) (T.L 0x3e42ce3cf42fd08ec2fb08e82fa0ae8a3f0bfc2)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2cbce2cf8bfe2cecbfb2ce8b0a2f3cb3f2ffcb) (T.L 0xc907e0ba70bd82cd626c06d01f158311ac0fc2cdc29d02640350a7c09a01a80)) (T.N (T.L 0x36543550b4d795cd55195ce393552948f556b0ff553b4db83201bbc68059a83) (T.L 0x3e41ce60f41fd04ec1fb04e81fa073d83f07fc1))) (T.N (T.N (T.L 0x138da406b480923c90ce3638a3d210813e37f487340b8aee292992f2a3ca0a66fca) (T.L 0x3e42ce50f42fd08ec2fb08e82fa0b3d43f0bfc2)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x1b07e08a707d81cd537817904f548339f81fc20dc119077413504681df05fc1)))) (T.N (T.N (T.N (T.L 0xad0e9c3b90dd86de19c4c791a78bbd0ea43b70e983e514693da1940edf19fca) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2c9ce25f86ab0dec6ae0de86af0ee83bf0ea83) (T.L 0xac0fd87b80dd87de1ef03c226a0302272097339ecc0827dc7da1d28c))) (T.N (T.N (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca) (T.L 0xf82bc8acd30c8aed08f4cc22bf0a022b20a7334ec7082bcca2f08e87)) (T.N (T.L 0x7844e441e4be11f230c5a3140c57dc6b34432322c58b0f396341ce0cd36b050c168ac5fc3008cfe5a10fc41d8913333cccd012c038f0e283) (T.L 0x2ccce30f8cfe30eccfb30e8c0a333cc3f33fcc))))) (T.N (T.N (T.N (T.N (T.L 0x3616b46f6156c6b9199c6de15b46811ef467e16a463715ec5102f7c58075fc5) (T.L 0x2d1ce44f91fe44ed1fb44e910a473d13f47fd1)) (T.N (T.L 0x39cce71ac6ab19b86ae19bc6af1ae866a1aa86) (T.L 0x1b12b06a7129c1b81a6c16d05a064221ac1a81adc19d06641b5067c19a05a81))) (T.N (T.N (T.L 0x3e45ce60f45fd14ec5fb14e85fa173d83f17fc5) (T.L 0x3244ad269c90912e49763b344343060c928f50bbd265cda92674da63a989e5373c4)) (T.N (T.L 0xe435e0e3663e52ac27d935e4f34ab825d93de4f1cabc26a09c35afa18450dd8f74f40a1f7f7d3bf84022) (T.L 0x2b41b906f41a904ec4ae04e84af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf) (T.L 0x2746b47a71ee474926d87bd1c5892b44f8da91d213b71cb9145362822a44fcd)) (T.N (T.L 0x32532d4db16d2352dbac5a8d60b6fb5f672b797494dc544d5f4cdbd7ef4a4225095be2321a4825889264edca3b6e21a6660e9b) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0xe438d9df83419dec1335d2401e63e8125097c35080fc36103d15a74b2620ddd117a64be010c1d) (T.L 0x3c5ded3b35023499ce67262443476d8e8e07a4ebd3a5c9fd41a4ed93798eb739ed42554d5a8f13fcd)) (T.N (T.L 0x1b09c64cd93f843c907465d0d892b70db8391934663798de7e2c8c77e3886839a097c58ddf374dcd66e2ec084a847d3a020a88) (T.L 0x1b0b270c9c01b01720a3216d4214bb0bb82d9d4de666c36128b08b2232d0814af0b2910a413e42f844886321b3209802e10b813b411207767b842f10bc13a43bc4ba133d02a10a81)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x361ab47a7096c7b91d9c79b09b47c136f476b0aa47b709b82102e6824045a82) (T.L 0x2d18b44ad1ab44b91ae44bd10a462912a46a91)) (T.N (T.L 0x3a3ce8dac7ab1db87ae1dbc7af1ee876a1ea87) (T.L 0x1e96b07a733ca3b81f7a58eb1a078329f96a81dedc6e73b9c7a71bdcef71fd6))) (T.N (T.N (T.L 0x2b42b90af42a908ec6ae08e86af0ae82bf0aa82) (T.L 0xd82e1c436346cdc917d0b095e9c4215370bcd5f345ce5c90a86139c4cb5f50b3d3458dfd5f45919363143b1664e7786984c534d4dca173c5)) (T.N (T.L 0x384c8d21c8d87209c84ea025dac39729f2368d55b9991f3182248b8391898b2b392613090c92321888e2b0606838acafe2ca15c482315e2549882e29ecb2256ecf0c6e895d024e981a25e8bfa2c815004bfcb) (T.L 0xe175e0bd2249cc4b353a1a121626f82d4890e6c85d747ae0f1278c92ce362d5712491d18274c9d37a18c9e7e05dc248f8d023face8423212b33cecd226069f9f7ce8daf3b3cd)))) (T.N (T.N (T.N (T.L 0x16c16705ac15605b815905bc15a059416a05541) (T.L 0x361a9c69b0927592e4093818e0b93b6c67377956169c5849579d6bdb1a089714584690321e9d36dd62672dc53b9221e6614ea4)) (T.N (T.L 0xd891b16d831c954b8ab1ba36ee1bed262d967266c88b406246d22789c132f498335f93be4311fb725eda7b4deca8887eda602d293fa288167f4dfca) (T.L 0x18daf82a9c30b396ccec6ae1067aa2e1de30e196da9e4ce36a3967c4df0a424cf8e8479cd3260e219ae6c9436f5828edf31a96))) (T.N (T.N (T.L 0x2d1ab03ed1b4c4bc0d0842918a42a80ef86192acc32e18b825960bc6ef1ae862a18a82) (T.L 0x390b8d5c9cdc610d844b13e4e0613b57895e2456161e4e86371c4295ef57d63a458d93b74e773aec55938d614a13d4e4532285)) (T.N (T.L 0xe17f48c1b749c9726d2caf133e0e523085f748335e128338a8b49c4c247d24838574ccdb761899e76392817ca49c255acb3e2bf0e847f2157b60eca6674cd57029e981a2128af02b3ca803da8b) (T.L 0x3849b12761d9c764c8932718c3630b43f8614a7ad0d91dec2ee0b46322cdb90d849612061d242524c922248992771ccc17af0b833e0d22b36a43284a109c47a312e248dcc2e0c892bb0ceab2f0e28dba0ca83))))) (T.N (T.N (T.N (T.N (T.L 0x2cb8b2cacbab2cb8bae2cbcb0a2e28b2a2ea8b) (T.L 0x8d06b0b0603d84b82e2417912f0b8319f84a82cdc4191374435123c18a05fc4)) (T.N (T.L 0x367435d0b6579dcd7519dde7535dc120f5d6b2bf5d7b45b8a1023bd18081a8a) (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81))) (T.N (T.N (T.L 0xc91e4d5361c6c71e97d0909368ce213b347cd37792ce3585b92571c7cb375093d1c587fd37454191e30e3b37764661688e601ac061f977d2) (T.L 0xb4e8d3b492724a84cf1357125248240ed399d5ce20918341de499e56f4e2b38f880137649b7544500494d5cf524280)) (T.N (T.L 0xe16b4882719c944b1fc48589be095220390216b357ce1e2cc712091a1821363d3236d6861a7968e330538168a467c2709c2b31ac54c9dcd46e15996701c6969f59bc5f01ebcc20333c7) (T.L 0xe119c872708d884e9fc57ac31723f21e9c2528d916315f348b8311889b0ae4061189064920e07921b9c2c15fa0c68150908331ac2015eac9a900a0cc45e30c260adc27b2488cbb003102509e895a9a682ba02fc0)))) (T.N (T.N (T.N (T.L 0xd7819ecd7919ede79c4e4d7a78d3d7bf5e7b3fecfd00c6996f3d41eef3efcf) (T.L 0x87131833657e0ff818242317bb0fcd08d1e86131c3b611240bc3df06421b096541bf064878760b71044c11459843539e93ca0814e65233c2)) (T.N (T.L 0xe421e204b452d94b29391a14fe46f6182c5984d908cd588c9126a2e48b15853db3e3a46b4309b2b1521c48813206226dcf7b40b918852ed0da3d28aba40a91) (T.L 0x360f784270f360eb10a343d83983ee1023459c8760b79a38479c8c11b056160108c7e0f1164828980370c6437b0cec28890891dd0c6801a0de83df0dfc3))) (T.N (T.N (T.L 0x271f192364bc4ead15790313bb4dce18d21861f1d2c796798bd36f45810308e013aa45c484764374845c1150895b514e964a1a945100b3c6) (T.L 0xb41635b8d02905068484d3148c4cdc97b4946862c8de8738e344936186575108134ac8fd39593fe3a107d1439897787de1e524d5f1f877e1)) (T.N (T.L 0x9c6b246c618d861e5d3a45c4d493646b346b8251868b1f38c18689084d5e49ac71b05f6824f4642520db2b1eac5842321b8c6c9963718ecc226eec5d0186a24a607d7af1481b0032a85) (T.L 0x3486d25c9c81b0bc46588ab055e4c856b8144973233782ce9dc46245860638334c6d35e1889e69e42815af05c230a40a81408ceb27106845b20cb31cdc22e0199a350a7da1a08bc0df09a89))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x363fe49f6256c9cd3dd89ce21e499418f4f3e23f493b38ec81003bc7804efc7) (T.L 0x3e44ce4cf44fd10ec4fb10e84fa133d33f13fc4)) (T.N (T.L 0x38fce3df89fe25ec9fb25e89fa273cf7f27fc9) (T.L 0x2d0be09a70fd83cd4fb42790df09970af42fc24dc32e0bb82350cbc2ef0afc2))) (T.N (T.N (T.L 0x2cace29f88fe21ec8fb21e88fa233ca7f23fc8) (T.L 0xc90fe08a713d84cd466c06d01f081619ac0fc20dc49d0264035127c09a01a80)) (T.N (T.L 0x324c4b26b48f9229c8de236c88e3cf89fd200914c50ecf2e3cec9da20e89df20fc9) (T.L 0x3e43ce44f43fd0cec3fb0ce83fa0f3d13f0ffc3)))) (T.N (T.N (T.N (T.L 0x2cbce2df87fe1dec7fb1de87fa1f3cb7f1ffc7) (T.L 0x9316b46a71ae462c22d86bd1a5c42910a40a91b44cb718b8465373c22a10a80)) (T.N (T.L 0xac1bd87b819d87de1d24e791e78ebc1aa063b4bdc7d03068eda1d40cdf1efc9) (T.L 0x3e42ce40f42fd08ec2fb08e82fa0ae863f0bfc2))) (T.N (T.N (T.L 0x4b1e9009b174c2bc010826b20f87a802f88191ecc16e20ec759327c59a16e886a20fc7) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x392ce49ac5ab15b85ae15bc5af16e856a16a85) (T.L 0xac17d82b814c92de09a05424aa0502493123709ec20c4bdc21a09e82))))) (T.N (T.N (T.N (T.N (T.L 0x3e47ce80f47fd1cec7fb1ce87fa1f3e03f1ffc7) (T.L 0x8d082520603d86cd4a2427918f528325f86fd48dc6191b746351a3c28a09fc6)) (T.N (T.L 0x368036006817a0cd811a0de81360c12cf607e37f607b59ecd102fbd6808dfcd) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0x6c7a412b4c093bd87de1de473d390877e1ff4e371c647dd1cd471a1de87f51dfc7) (T.L 0xb518d47497725e84cf139717525c240ed459dbce2c6263428e0e9e6ef512b44f8b0138769b76c45504a0d5ff568280)) (T.N (T.L 0xc94f48b2725c9a4b2bc4b5863e0f522c395646335dce2a2cc712d253182ce0fd32f6dc862679c8e330598178a497c6b08f2b31ac8c83dcda6e2199c702869c9f71bc8f02abcc20333ca) (T.L 0xe125c8a2710d8b4ea7e58ac31725f22a9c45b60853317734bb83118b9b12e406124909492ce0a92279c4c177a0c68210958331ac40176acfa900a0cc47630c2612dc43b3c88cbb003152510e8f5a62684ba02fc0)))) (T.N (T.N (T.N (T.L 0xd869c3cd851a1ed1dc504d852413d87f61260e983d0161412f1d421ef1efc7) (T.L 0x871b185366fe14f8242443187b52cd10d21861b1c5b619240bd49f09422709c5427f094884763b71844c11599863541e99ca10150652f3c4)) (T.N (T.L 0x12d6f927d890b216c9ed5335c67522e78b20d186d51e49db5238d7c40f5c4240ac8487dcd07b5621aae55e956f342888a21a8d) (T.L 0x36147855b0d3616b15a357d85984ee1523599cb761379e385b9cbc12705c160108c7e1711c8c5898037146457b14ec4889c896dd146801a15e85df15fc5))) (T.N (T.N (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83) (T.L 0xb42234f8d02908069084e315cc4cdca3b0e46922cbde93391345d364866f5158138acbfd45599fe4610ad15788e7793de4c568d621f937e4)) (T.N (T.L 0x9c7b249c624d891e753a75c656d32163349b83d1898b2b38c187890b4d7649ec727062e83cf49426a0cf2b2aac8842f1228c3f88f3724ecc223eec8d027693ca987ddaf2080f0032a88) (T.L 0x3489d2749cb1b13c49584eb085e65913b82049d32337848b3dc49614c60938334c9d37618b9e79e448172f08c230a40a82008ceb3f109847320cb328dc42e0199e35127de1a10bc0df10a8f)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3677e4bf62d6cbcd75d8b8b15e4b941cf5d2b17f4b3b58b8510022858078a85) (T.L 0x2d3ce4cf93fe4ced3fb4ce930a4f3d33f4ffd3)) (T.N (T.L 0x39dce75f8bfe2decbfb2de8bfa2f3dd7f2ffcb) (T.L 0x2d0be0ba70e9c1cd7a6c16d05f0b9709ac1fc2edc19d06641b5067c19a05a81))) (T.N (T.N (T.L 0xb4ce1109ccf1396c65e5371b893049b675f3887138621384ac84d46cf58c248f887e2aac5be16121c84acc43760ec87b2911bae152887a2abc5cf22e85bf16a85) (T.L 0xc93b4998708d8ec90fc540b4884f641a606cd38499461e6c0ce49c4b243125571512479e032d2941a04f3d38587c42e11f8c263103b49ddbe535162)) (T.N (T.L 0x4b2eb45a72a9c5b91778a8e3ef458355ac6a916dc52e3fb8f4a7f68adf29a86) (T.L 0x2b41b906f41a904ec3ae04e83af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2d1ce45f89fe25ec9fb25e89fa273d17f27fc9) (T.L 0x632ab47a71ee472c2ad87bd1d0852b4ca40a91e106b71cb9345373c22a4ca80)) (T.N (T.L 0xac1fd89b81dd898b18d0d7926796bc1ea077357dc9d0346968f1940d8a18a86) (T.L 0x3e42ce68f42fd08ec2fb08e82fa0ae873f0bfc2))) (T.N (T.N (T.L 0xad1a9c6b91919cce26f464282a460111320b719b850c829864a25bc5) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2cfce3cf8fab18ecfae18e8faf1ae86bf1aa86) (T.L 0xac1bd82b819d8dde0af06c23ea06023f20f3708b81083fdc21a08bc1))))) (T.N (T.N (T.N (T.N (T.L 0x3673e49f6256c9cd71d89de25e498110f5c7e37f493b5decd1003bc8806efc8) (T.L 0x2b41b906f41a904ed1ae04e91af06e81bf06a81)) (T.N (T.L 0x39cce71f89fe25ec9fb25e89fa273dc7f27fc9) (T.L 0x2d0be09a70fd83cd77b42790df09970af42fc24dc32e0bb82350cbc2ef0afc2))) (T.N (T.N (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd) (T.L 0xc90fe0d06069c1cd426c06d00f501619ac0fc36dc19d02640b5067c09a01a80)) (T.N (T.L 0x390b4b26b0ff8428cfce272c98e30f89fc40090c840dd72e30ec94a24e89cf24fc9) (T.L 0x3e43ce40f43fd0cec3fb0ce83fa0f3d03f0ffc3)))) (T.N (T.N (T.N (T.L 0x2cece39f88fe21ec8fb21e88fa233ce7f23fc8) (T.L 0x2746b46a71ae466d46d86bd1a0c72b44a40a91b453b718b91452f3c22a44a80)) (T.N (T.L 0xac1bd88b819d88de20d0b7922797bc1aa067b53dc8d02c697da2140bdf21fcc) (T.L 0x3e42ce68f42fd08ec2fb08e82fa0ae863f0bfc2))) (T.N (T.N (T.L 0xb410b451e62904f65085a3159904892a60476522c7ce2339b241935e862a5048168ac7fc2d594fe6c652841b9937753dd4d009c084a233c8) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2ccce30f8cfe30eccfb30e8c0a333cc3f33fcc) (T.L 0x1b13634cd951e5571ba31549b214bb13cd7d195de6779f611cb05b2172cf814af13290df826b11f42c46d318b316cd31909ec26e1111b77677421a09e826f137c2ba0ee842a0dfc2))))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x399ce65ac5ab15b85ae15bc5af16e856a16a85) (T.L 0x8d0ab0506042d7b8166c06d01a051619ac0a815ed19d026407a467c09a01a80)) (T.N (T.L 0x1e66b4506169c5b9166c58e56f454219f94a916dc56e23b887a3e7c59a16fc8) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0xd57d8fcd55d8fde3d2544d727947c47f4f7347dcfe00c6942f2d407ef2efcb) (T.L 0x610397ec2f34c232f397713ec8b8e0fa0bbc2e5c6fd32746e22eccb37123c37a13d517f47fd1)) (T.N (T.L 0xd2454910e57b0dcd4c8cdce55c51b236388681bf0c8c2788db334b88ae28bc83a1ebca7f3ffcf) (T.L 0xd5fc8fcd5dd91ed0df0fc257f0f025531c733db860c57ccf2f0dbc6)))) (T.N (T.N (T.N (T.L 0xf923d88cd51d88de2090679227953d53f483753dc8d00c695da21412df21fcb) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x394ce51f88fe21ec8fb21e88fa233d47f23fc8) (T.L 0x32517868b51360eb14a353d83983ae14233d190760f796383f4cee853058160508a7e0f1188c3c981370c6437b0dec9885088fdd0c6811a0de83df0dfc3))) (T.N (T.N (T.L 0x2cbce2cf8bfe2cecbfb2ce8b0a2f3cb3f2ffcb) (T.L 0x7838e498d07c4aa718854313cc4adc73349322e6c4cd0f39b3420e0b861304f8151ac4a91808bfe6e107c420984332e986c526d46ca0f3c3)) (T.N (T.L 0x18d24e6ab06f237b0cb832e0632377938b1e387e832f0cbc1b08d2b1ea060237f8a3c36110c46e30c732788cb33330d333420df33768e1f4ca87) (T.L 0x3e43ce34f43fd0cec3fb0ce83fa0ee863f0ffc3))))) (T.N (T.N (T.N (T.N (T.L 0x2b40b902f40a900ecbae00e8baf02e80bf02a80) (T.L 0x4b1be48060bd88cd6e2c48e64f5b8314ac4fd20ed92e67b993a663c48a10a84)) (T.N (T.L 0x324e2d39b13d219c91ad169c5f247b6067177954939c4f4d574c6bd82f458325082be0f1188c26cc9263adc5734621b2250e97) (T.L 0x39bce6df88fe21ec8fb21e88fa233db7f23fc8))) (T.N (T.N (T.L 0x4e3ab0406029c0b8126c06d02f041639ac0a812dc09d02640b5027c09a01a80) (T.L 0x399ce65f86ab11ec6ae11e86af12e84bf12a84)) (T.N (T.L 0x13a2a413c8c0e5f706cd5918e32533974d3ac91bc260db3e5ff0cc3531198c49cc86244dce4a873d73f5ffd7) (T.L 0xb58c640d901e4171fa30d6cf2137b47b91d9c7de6a6c76114b03b20f2cc8136f476b24f883e32f89c45a321b30edc76e24ec83b3111f776bb89da18e883a337c6ba273cc6a24fc8)))) (T.N (T.N (T.N (T.L 0xac2a9c1b8288cade70d092c2a78bbc2aa0a260698190086972f2d402ef2ca80) (T.L 0x2ca8b28acaab28b8aae28bca0a2a28a2a2aa8a)) (T.N (T.L 0x139cf93bd850e73b08cd559ce324739c6d3ad8ebc2109b3e73f45c32711d8c4d882e63adce3a733dc3f73fdc) (T.L 0xd77c9ccd74c9cce25f1c4273f1c027131c7b50ec90c73ed46f20e89))) (T.N (T.N (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81) (T.L 0xad0a9c2b9099c29b0af424282a425609320b709b840c829829f09bc4)) (T.N (T.L 0xe419b027253d07ac0bd8e5e3b345b809d8ede3b1c5680aa02c34efa1843dcd4f73b4051f837cebf8401e) (T.L 0x39ece79ac2ab09b82ae09bc2af0ae826a0aa82)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x363be46f6196c6cd39d86ce09e46c118f4e3e0bf463b34ec2100b3c28048fc2) (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca)) (T.N (T.L 0x38ece39f86fe19ec6fb19e86fa1b3ce7f1bfc6) (T.L 0x1b0434fa7069c0cd3e6c06d00f4f832dac0fc3adc09d02640b5027c09a01a80))) (T.N (T.N (T.L 0x38dce35f82fe09ec2fb09e82fa0b3cd7f0bfc2) (T.L 0xc907e02a713c8dcd273418e3df02970df90fc08ecf6e0fb833a3f281cf06fc3)) (T.N (T.L 0x4e2fe09a327c89cd3738b8e38f4d8330f8bfc24dcd6e17b853a39bc5ef16fc5) (T.L 0x2b40b902f40a900ec1ae00e81af02e80bf02a80)))) (T.N (T.N (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x6308247f2222472c0b2d0291e0c22b28f83a91c6523b40b8a450f3c32a28fc3)) (T.N (T.L 0xac1e8c7b81c8c7ce14d032c1e78dbc1ea07b31e887d00c68d4a15403cf14fc5) (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87))) (T.N (T.N (T.L 0xf80fd85cd45d85de1524e791678e7c0ff033747dc5e00468e6f0940bef0afc2) (T.L 0x390ce41f83fe0dec3fb0de83fa0f3d07f0ffc3)) (T.N (T.L 0x391ce45f85fe15ec5fb15e85fa173d17f17fc5) (T.L 0xf90fd83cd41d83ed05f0b4247f430245311732cb800c47dc32f04bc0))))) (T.N (T.N (T.N (T.N (T.L 0x360eb45f60c242b914c8ecd08e0ec11ef457e0ea45370dec3101b3c24029fc3) (T.L 0x2cece38f8efe38ecefb38e8e0a3b3ce3f3bfce)) (T.N (T.L 0x38560d48395dc7b35223733868b333954950b1c2c2135dd378a523d48f863e56ac5be1531fb320dd23b1a2183362b8570186949f50e86af16e85bf16a85) (T.L 0xb14cb5663306c1ac3171da7069c0ec322c89b033986150e068e23a5ebc31ac03e63f988c32cccb7027406e0111da602d409f01bc09a01a80))) (T.N (T.N (T.L 0x3e43ce4cf43fd0cec3fb0ce83fa0f3d33f0ffc3) (T.L 0xc907e47a71fd87cd6b3418e34f5a9721f97fd1ded02e37b8d7a43281cf06fcd)) (T.N (T.L 0x4e3fe075b48193cd4e2c58e55f078344ac5fc1cdd32e57b953a563c58a14a85) (T.L 0x2b40b902f40a900ec1ae00e81af02e80bf02a80)))) (T.N (T.N (T.N (T.L 0x2ca8b28acaab28b8aae28bca0a2a28a2a2aa8a) (T.L 0x9312b0aa32ae0a6d3ac8abc285882b39f8da82865cb328b8e4523bce2a39fcd)) (T.N (T.L 0x38576c68b54631dc91ac468d1a32fb5d7677792245ce1c38238c7bd76f54831d088be2521c8c1ecc7626add4b32e219664de8f) (T.L 0x2cb8b2cacbab2cb8bae2cbcb0a2e28b2a2ea8b))) (T.N (T.N (T.L 0xad129c4b9119c4ed0ce106d12795bd12a44b712984e0046952f0d40fef0efc3) (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd)) (T.N (T.L 0x39bce6dac4ab11b84ae11bc4af12e846a12a84) (T.L 0xac13c8fb810c9bed05a04426ea04026d31b733cb800c6fccf2f04bc0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x3667e49f6256c9cd65d89ce21e498118f593e23f493b54ec81003bc7806afc7) (T.L 0x3e44ce6cf44fd10ec4fb10e84fa133db3f13fc4)) (T.N (T.L 0x399ce65f89fe25ec9fb25e89fa273d97f27fc9) (T.L 0x2d0be09a70e9c1cd6e6c16d05f099709ac1fc26dc19d06641b5067c19a05a81))) (T.N (T.N (T.L 0x395ce55f88fe21ec8fb21e88fa233d57f23fc8) (T.L 0x384ec90eb08f8229c49b027806d01ac0fc200954c70dc49d01b809f01bc09a01a80)) (T.N (T.L 0xb54c644d911e4571ea31949e214bb0fb83c8cfde5a2ca612cb06b21b2cd814af0f2b38f893e36f8ec45e30fb31accf2e38ec93b3511e334fb8eda20e893a377c88a3b3cd2a38fc9) (T.L 0x2b41b906f41a904ec3ae04e83af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x3c50ed2624c9b759c98b5a2c84962d89db3ba49bd26040fd29a49d91f989b725ed1600ec002f23fc7) (T.L 0x9317e070b6b3502c232da7c1e5c42910a40fc1f6533b68b84654f3c22a10a80)) (T.N (T.L 0xd868b48d82dc8f4b60247061ee51dc2e6d167477948b3061a4d52791c12da064219f8ebe3311a733ced87b39eca887fdc7d04928efa2841abf25fca) (T.L 0x39096c2dc1c8dd2c76d836d0ef094238f42560bf4226042183a096823f0bfc2))) (T.N (T.N (T.L 0x4b1e9009b174c2bc010826b20f87a802f88191dccb6e20ec7514e7c59a16e886a20fc7) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2cece39ac5ab15b85ae15bc5af16e856a16a85) (T.L 0xac17d82b814c8ede09a05c23aa05023b20e3708b81083bdc21a08bc1))))) (T.N (T.N (T.N (T.N (T.L 0x3e47ce84f47fd1cec7fb1ce87fa1f3e13f1ffc7) (T.L 0x8d0425306002decd4e2418e78f539719f93fd4cede2e7bb9e3a7a3c18a05fd3)) (T.N (T.L 0x368436106857a1cd851a1de85361c12cf617e37f617b5decd102fbd78089fcd) (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81))) (T.N (T.N (T.L 0x6c7a40eb4c093bd87de1de473d390857e1ff4e371c647dd1cd471a1de87f51dfc7) (T.L 0x384c8d4a1c3c614d854b17e0e0617b52894a2461894e0e860f1c5294af52d66a4651da375a333aec65d68d5f4a17d5a452e286)) (T.N (T.L 0xc95348b2725c9a4b2bc4b5863e10522c396646335cce2a2cc712d254182ce10d32f6db862679b8e330598174a497c6b0902b31ac8c841cda6e2199b702869b9f6dbc8f02abcc20333ca) (T.L 0xe125c8a270cd8b4ea3e58ac31724f22a9c35b60854317334bb83118b9b0ee406124909492ce0a92279c3c173a0c68210968331ac30172ad0a900a0cc47230c260edc33b4088cbb00316250ce905a62683ba02fc0)))) (T.N (T.N (T.N (T.L 0xd21024fa70b34f6d36d823d3d080291ef47fd3f6552608b871013bc72a1efc7) (T.L 0x633b184723fc4ff824243313fb53cd0ce20925b1c4b2552407c3df09161b08f5427f094880767733c44c115d9853544d46ca0c151652f3c3)) (T.N (T.L 0x12d7f927d890b216c9ed5735b67562e68b20d186d55e49db5638d7c44f5b4244ac8487dcd17b5a21aae59e966f342888a21a8d) (T.L 0x36157859b0d3612b16a35bd849852e16235d9cb760f79d385f9cbc12705b160108c7e1311b8c5c98037106447b10ec38898897dd106801a11e84df11fc4))) (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0xb50871718336692c3c918e46a420252ec3b352cd1b392242a185c70d243cb4b516bc38f52166b599fd4b4561d6a30e2614ec6dda1ddfc568d5a358f286cf1b3d2)) (T.N (T.L 0x9c77249c624d891e713a25c656d42163349b8411898b2b38c187490b4d7249dc727063e840f49426a0d02b2aac8842f1238c438903724ecc2242ec8d027694ca947dcaf208100032a88) (T.L 0x3489d2709cb1b0fc495852b085e65914b82049c32337838b41c49615060938334c9d37218b9e75e43816ef08c230a40a82008ceb43109846f20cb328dc32e0199d350e7dd1a0cbc0df0ca90)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x361024ef6117a4cd38c92de10e128114f4e7e13f4e3711ec4102b7c48075fc4) (T.L 0x2d2ce48f92fe48ed2fb48e920a4b3d23f4bfd2)) (T.N (T.L 0x9d9f927d890b296c9ed5335867522e3de24e176d51e49db523a37c45f164245ac68469cd17359107ae712a39f5028adf27aa2) (T.L 0xb15360927312cdad2d609a72e9c1dc266cb9b06e401854e0a9e2e0556819ac1bd02a408c8edcbb7067416e0511fa606d419f05bc19a05a81))) (T.N (T.N (T.L 0x3e44ce64f44fd10ec4fb10e84fa133d93f13fc4) (T.L 0xad229c8b921d8dde36f48c266a485635320b721b870c669886f31bc7)) (T.N (T.L 0xe431e0d3667e53ac23d945e53349b821d94de531c9bc22a08c35efa2842cdd9f7534091f837d4bf88023) (T.L 0x2b41b906f41a905ecdae05e8daf06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf) (T.L 0x2746b45a716e454922d85bd145882b48ac7a915214b714b9245322822a48a87)) (T.N (T.L 0x32546c4760bd2312dcad569d50b73b6067277984951e554d634cc6846f494221096be1b21b48218886246dc93b7221b6664e9c) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0xe434d9dac1c19dec12e072401e64e812508bc1d080a81e103d15e74a2618ddd117a64ae011d55) (T.L 0x3c5ded37350234d9cd67226cd3476d8d8e07a4dbd365c8fd41a4dd93398db735cd5255ad479f36a87)) (T.N (T.L 0x1b08c650d94f843c907469d0c892770cb8351944667799de822c6c7823866835a087c5cde03751cd76e2ac064a887d4a018a86) (T.L 0x1b0a270c9c01b01715a319495214fb0ab82918bde6a6c36124b06b21b2d0814ef0a6b34a413e42f8d488a322b3189806e34b813b41121776bb8dda30bc13a437ccba373d06a34a81))))) (T.N (T.N (T.N (T.N (T.L 0x360eb44f60d6c4b9119c4ed09b44c12af44bd0aa44370dec32023bc28066fc2) (T.L 0x2cece38f8efe38ecefb38e8e0a3b3ce3f3bfce)) (T.N (T.L 0x398ce61ac4ab11b84ae11bc4af12e846a12a84) (T.L 0x1b06b04a7069c0b8126c06d01a044215ac0a812dc09d02640b5027c09a01a80))) (T.N (T.N (T.L 0x3e43ce50f43fd0cec3fb0ce83fa0f3d43f0ffc3) (T.L 0xc907e4aa72bd8acd5f3418e54f579725ac6fd28ed56e27b893a57281cf05a86)) (T.N (T.L 0xe425e0a3653e4ff8281945e6f347cd50c97ce471c77c2bf0ac34af9d8420dd4f7534074f473d1bf74017) (T.L 0x2b40b902f40a900ec1ae00e81af02e80bf02a80)))) (T.N (T.N (T.N (T.L 0x3e42ce30f42fd08ec2fb08e82fa0b3cc3f0bfc2) (T.L 0x273824bf23224b6d3b2d9292e0c72b38ac6a92f6523b64b8e45262862a38a86)) (T.N (T.L 0x36196c5f608d2252deac4a8d2a32fb5b671f7931864e1a4d4f4c9bd6ef478329ad1be1521a8c2acca625edc7b32d1156651e91) (T.L 0x2cb8b2cacbab2cb8bae2cbcb0a2e28b2a2ea8b))) (T.N (T.N (T.L 0xac1bd82b819d91de0af064266a0656453193709ec20c67dc21a09e82) (T.L 0x399ce65f89ab19ec9ae19e89af1ae86bf1aa86)) (T.N (T.L 0x4e7a9060e7b7091264d191c671db682af0a7e47f917d6dcd7b0153dea0150107f47fd1) (T.L 0x3248c620d881b2171ca31549c213f348cd7d188de5b79f611cb05b2172cd813cf482904a403e36f81487631db314dc82e04b803b3511c3343b812f04bc03a37bc1ba073cd2a04a80)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf) (T.L 0x1b0fe4ba70fd83cd766c06d01f1a1605ac0fd2cdc39d02640350e7c09a01a80)) (T.N (T.L 0x1e6be0b06402d5cd6b79a8e55f0b4215ac4fc2ded16e23b887a45bc8ef21a84) (T.L 0x39dce75f8bfe2decbfb2de8bfa2f3dd7f2ffcb))) (T.N (T.N (T.L 0xc91c6d42720d871e87c520b388626416605cd1c4994613789ce39c4b2431e607149244db272ce94160623d1d081c42e1229d1a3177b25dd6e008c03) (T.L 0x3d09ec1b358234118b671624271461a29e15a06bc1a5c5fc24f1f1d8dcdf2604ed72530d581a07fc3)) (T.N (T.L 0x4e84391ed199c66d1ad869e19a054265f91024bf91b7182224f86bcd7f47fd1) (T.L 0xb41b24a6350b42ac3571ea337c91cd2a2cced0b3981840e078e320503d2af427e4bf928c34dca7344b826e1511ef3452a22f09bc5ef0afc2)))) (T.N (T.N (T.N (T.L 0xad129c4b911d88ce18905792278ebd12a44b712984d0086954a19420cf18fc6) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x394ce51f88ab11ec8ae11e88af12e84bf12a84) (T.L 0xac13d82b810c94de0af04c252a0402513203709ec20c53dc21a09e82))) (T.N (T.N (T.L 0x396ce59f86fe19ec6fb19e86fa1b3d67f1bfc6) (T.L 0xad169c1b914c969b06f45c25aa45025931fb705b810c5a9819f05bc1)) (T.N (T.L 0x349c4e6eb05f61bb50cd7ae05761b7938b1e3873d7af50bc170992b1ea050267f8d7d1a10ac4713187333990b7433197718319f71b6901f4ca87) (T.L 0x3e42ce64f42fd08ec2fb08e82fa0ae853f0bfc2))))) (T.N (T.N (T.N (T.N (T.L 0x3e44ce2cf44fd10ec4fb10e84fa133cb3f13fc4) (T.L 0x4b27e0b0603c8bcd362c88e50f4d4218ac8fc2ced42e53b943a523c88a20a88)) (T.N (T.L 0x38546c31b11d2252d9ac368cdf237b5723726c62451c506d1b4c96831f0d8329acebe1d21c8c2acca6231ccd7b391136649e8e) (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd))) (T.N (T.N (T.L 0x1b12b08a713d84b8237847912f08810df84a820dc419137443510684df11fc4) (T.L 0x394ce51f89ab21ec9ae21e89af22e88bf22a88)) (T.N (T.L 0x4e669080e677092330d142c32c8c682af0a7e3bf8e2832cccb01d3d9a01d00f7f3bfce) (T.L 0xe5b2d0eb49ad229c9ed0f6c98e30a40a9200994c66dc82e0cb802f0cbc0ef0ca80)))) (T.N (T.N (T.N (T.L 0xac169c2b814c93ed10d0a4d552416816a05260a98290021412f1140aef12fc4) (T.L 0x393ce4dac5ab15b85ae15bc5af16e856a16a85)) (T.N (T.L 0x1395a4169c60e56605b9188cd8b6b3952c36c8d7c3108c3e56a46c32b1138c45ccae235ccc7a3f3d53f57fd5) (T.L 0xad169c0b9159c59b02f454256a450255315b701b800c569809f01bc0))) (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0xf92bd8acd31d8acd0cf4cc24bf4a56293173b4db880c4bdcaca0dbc8)) (T.N (T.L 0xe425e0a364bc56f82bc8c5e5e246cd48c8cce3a1867c2bf0ac346f988440dd2f3334164f3b3cebf6000c) (T.L 0x2b40b902f40a900ec3ae00e83af02e80bf02a80)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3e42ce28f42fd08ec2fb08e82fa0b3ca3f0bfc2) (T.L 0x4b1eb48522bc8ab9233878e56f48161cf87a921ccd2e57b953a55287cf1cfc7)) (T.N (T.L 0x723eb08a32178db820c8cce18e0cc11ef083e1aa08b320ec62017bc54026fc5) (T.L 0x2ccce30f8cab20eccae20e8caf22e88bf22a88))) (T.N (T.N (T.L 0x6c2a40ab46f91bd82de09e427c1e0417e0bf463708642dd08d421a09e82f509fc2) (T.L 0x395ce55f87fe1dec7fb1de87fa1f3d57f1ffc7)) (T.N (T.L 0x392ce49f86fe19ec6fb19e86fa1b3d27f1bfc6) (T.L 0x2d07e06a71fd87cd57b418e2df06833af41fc19ecf2e07b817a3cbc1ef06fc1)))) (T.N (T.N (T.N (T.L 0xf917d83cd45d85ed09c4b791678a3d47f45370fdc3d0046922f0940eef0afc2) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x391ce45f85fe15ec5fb15e85fa173d17f17fc5) (T.L 0x38502d1db046318d81ac3a8cef606247234f7942440e134d538c6291ef048310581be272138c1acc6261ecd337062116654d41))) (T.N (T.N (T.L 0x3e43ce40f43fd0cec3fb0ce83fa0f3d03f0ffc3) (T.L 0xd21424bf24334b18171d63d2e5c76b1df95fd2f1053759b87651f3c16a1efc7)) (T.N (T.L 0xf82fc8bcd40c8bce14f50c22ff0b022f20b7b38ec5082fccb4a14e85) (T.L 0x3e41ce2cf41fd04ec1fb04e81fa073cb3f07fc1))))) (T.N (T.N (T.N (T.N (T.L 0x29c2b90af42a90adc2a60ad42a50ae82bf0aa82) (T.L 0xc912b475223d8eb91f3448e42f479728a41a91decd6e37b8d7a37284cf10a81)) (T.N (T.L 0x723ab07a31d793b81cc8bce30e0b683af077e26a07b31dec9201bbc64022fc6) (T.L 0x3e44ce2cf44fd10ec4fb10e84fa12e873f13fc4))) (T.N (T.N (T.L 0x6c5a412b490927d85de15e453d250847e17f493714645dd14d451a15e85f515fc5) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x1b13e09a713d84cd437847910f508331f84fc24dc419137443510684df11fc4)))) (T.N (T.N (T.N (T.L 0xf91a9c38921d869b09c4a79192422923f46260e983900468f9f0940c9a09a82) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c88b21f86fe19ec6fb19e86fa1a2887f1bfc6) (T.L 0xf81a8c8b8208c8ed11f068323f060222308b320b8708228882f10bc7))) (T.N (T.N (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83) (T.L 0xd21824af24734a181b1d23d2858d9705ac1fd2b106734674145366819505a81)) (T.N (T.L 0xf82bc8acd44c8ace18f51c22bf0a022b20a7b30ec6082bcca4a18e86) (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x361eb48a7096c8b9219c89b09b489426f486b0aa48b709b82102e6828079a82) (T.L 0x399ce65ac9ab25b89ae25bc9af26e896a26a89)) (T.N (T.L 0x39dce75ac8ab21b88ae21bc8af22e886a22a88) (T.L 0x1b12b08a713d84b8237847911a088329f84a820dc419137443510684df11fc4))) (T.N (T.N (T.L 0x2b42b90af42a908ec7ae08e87af0ae82bf0aa82) (T.L 0x3246093fd95091b34f76573463448712861750b3d3e5d3fd3e753a617dd5e54f3c6)) (T.N (T.L 0xe1661d6ac3fe0ff23d91a2167b10323f398346ce0f9282059bc43f0f023ff8b3c3f11b4c5320fb341ecb333e88ff33d80a2f28810) (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf)))) (T.N (T.N (T.N (T.L 0x16c16705ac15605b815905bc15a059416a05541) (T.L 0x36129c4b60a273d2de583948e0b7bb61464f7906149e5449439cfbd86f12971858569032171d4edcf2656dc63b7a2176618e9e)) (T.N (T.L 0xd879b0f6c51c904b72b14a352e14ec522d132877968b3061e4d5a38b6851f102b45f8ebe3311a7342ccd7b39eca446688d602d28efa28c217f39fca) (T.L 0x2cd8b34acdab34b8dae34bcd0a3628d2a36a8d))) (T.N (T.N (T.L 0x2d1eb03ed1f4c5bc0d085291ca42a80ef87192acc32e1cb825150bc7ef1ee872a1ca82) (T.L 0x61439eed3f350465739e714b2e04914a4fbd3f594fd4075b3b80dd537152857a17d543f7bfde)) (T.N (T.L 0xe16971e5278c5eec3c8cf347ac8fc17af0f017b11ee23eccf447811e702929ff029011) (T.L 0xe5a1e7835e067979e645b35e237cc91467b79b8b3f2d3c15ff5ec45ced33778b8f2e0fb8ff778bd32f3fbcf2a3efcf))))) (T.N (T.N (T.N (T.N (T.L 0x3a0ce81f89fe25ec9fb25e89fa273e07f27fc9) (T.L 0xc917e09060fd99cd573458e79f098328a41fc24ede2e7bb9e3a7b285cf14a81)) (T.N (T.L 0x3683e49f6256c9cd81d89de25e49c134f606b3ff493b71b8f10277c94041a8f) (T.L 0x2b42b90af42a908ec5ae08e85af0ae82bf0aa82))) (T.N (T.N (T.L 0xc92c9cc362c6cb4b27c54ad3c2d6646734bb93f389ce4c90e86331cbcb4f5183d2d085a93f458192531d3b4f762776fde290098024a273c9) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2d1ce44f91ab3ced1ae3ce91af3ee8fbf3ea8f) (T.L 0x318d391ab0fa70b34db84ae0f324779d8b3a38ee848f4dbc3f0912b3aa0f0246a433c4610ac46a312732f89237373113344211a60b6971f74a8e)))) (T.N (T.N (T.N (T.L 0xf933d8c8941d8cde30d1979327912943f4c3b7fdcc900469c6f25416ef26fc9) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90) (T.L 0xac429c4b8408d0ed16f108342a1002423102610b8208429842f14bc2))) (T.N (T.N (T.L 0xb810859cd3118c8b24b04795ad968e24a513d320436b1eac79d1cdcc2f24e8a804ea87) (T.L 0x7858b488d0fc520684851213cc52dc8e24846862469b0739d343136186165078144acda81d5a1fe7610bc4338937787de18520d5d9f06681)) (T.N (T.L 0x324ac628d8a1b29724a3214a4215f34ab85118ade6a2cb6134b08b2232d2815cf4a2b44acf3e4af91c476314b320dca2e44b8f3b491243363b919f1cbcf3a4a6878a473d22a44a8f) (T.L 0x2b44b910a44a910b84ae10bc4af12e842a12a84)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7) (T.L 0x1e47e450617d85cd477858e39f0f9720a41fd14ece2e3bb8e3a3b685df14a81)) (T.N (T.L 0x722be05f22978fcd3d18fce1134f6829f053e13f057328ec4200fbc3401afc3) (T.L 0x391ce45f85fe15ec5fb15e85fa173d17f17fc5))) (T.N (T.N (T.L 0xf913d84cd35d84de10d05791278c3d37f443737dc4d01468cda11405df11fcb) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x38dce35f84fe11ec4fb11e84fa133cd7f13fc4) (T.L 0x4b17e040b2bc8dcd3b3858e21f048324f85fc11eca2e23b887a29285cf14fc5)))) (T.N (T.N (T.N (T.L 0xf90fd838919d83de0dc48790e787291bf433b2fdc3900468dda0d409df0efc7) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c68b19f83fe0dec3fb0de83fa0e2867f0ffc3) (T.L 0xf80e8c6b8188c6ce29f03831bf03021a306b319ec8081a8866f15288))) (T.N (T.N (T.L 0x38bce2dac2ab09b82ae09bc2af0ae826a0aa82) (T.L 0xd20eb02f22ee02180f1d0680b5929705ac1a80b1033742741754a6819505a81)) (T.N (T.L 0xad0a9c2b9099c29b0af42c222a420223208b708ec308229829f08e83) (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8))))) (T.N (T.N (T.N (T.N (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81) (T.L 0xc91025006082dbcd433448e6cf508325f9afd40edb2e6fb9b3a6f284cf11fda)) (T.N (T.L 0xe16db0f6c55c8e4b8ab49a726e15ed262d167262c6ce3091b4d5a7896856f492b45f8cbe1f119b725ed27b31eca446bcd0604928caf1c8187f32fc7) (T.L 0x2d0ce40f90fe40ed0fb40e900a433d03f43fd0))) (T.N (T.N (T.L 0x6c5a412b4d0937d85de15e453d350847e17f4d3714645dd14d451a15e85f515fc5) (T.L 0xc6101840e6fb4fcd384a3ce6dc53cb91244bd3ff0d8c24ee47b69b9a59012846f016803f6ffdb)) (T.N (T.L 0xd8517255294c5bec3c8cf346ec8fc16ef0f016f11be23eccf449411bb01d2a0a01d011) (T.L 0xe591e9435b066d7a5645b35b6750c91469779c8b3f6d4c15ff5bc45edd4376cb8f3b3bb8ff76e7d42f3fbcf2a3efcf)))) (T.N (T.N (T.N (T.L 0xd7a9c3cd78c9a9b05c4f4d792413d7bf1a260e98390046989f054069a05a81) (T.L 0xd27949e0e6bb50892c49ece68d1ecb96384bd43f098c4cee57b6db9bae6a3c425001403f6bfda)) (T.N (T.L 0x12d2f927d890b216c9ec42e0b23422e18b20d142c41e49e34238c7c3ef0b423dac78471ccfb32e215ae45e916f302888a21a8c) (T.L 0x1e227845b0c366ab11a34419a8952e1123488cc324b799384b8ccc127056160a0cc7e3f1168c489823768b907b3cb8b8884892ee406822f4128fef41fcf))) (T.N (T.N (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83) (T.L 0xb41a34e8d0a9060b6884d314d906dc8e606467e6c4de7ee40344d35f86125068135ac4fd3d59fa90210ad144984777fedac554d5c2f6bbda)) (T.N (T.L 0xe16a719d26cd89095bc8f216b71bcd24c8f8b2b39d716cd1c383e4a4816ba0efc3c08fab18f0f845311cc83f88e3725b86333fccfd02480e) (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x12cda41d60af93fd8f8b2239d3d550802b23f4f3b75b8cee30e9d8f20bc80a74a88) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2d5ce54f95fe54ed5fb54e950a573d53f57fd5) (T.L 0x390c2d1ab0ef8569c79b127846d10a43fc54095c856dc49d10b839f10bc39a10a83))) (T.N (T.N (T.L 0xb4e93089cea12979e5e9f72189384a1462738b7145e664d9d842d46cf53c280f8b7e36ac8be2121f4ca18827b60ecb7b35121ae2128b7a36bc8cf2ee88bf22a88) (T.L 0x3247ac23d9b091ee08766e6c0343cb0c861b50dbc20591a82230cf397ddb852a680)) (T.N (T.L 0x324bc62cd8b4b25728a3296d8216b34bb85918bde722ce6140b0ab22b2d38168f4b2b50ad23e4ef94c482316b328dcb2e50b923b4d1287773b94da34bd23a4f7cd8a533d32a50a92) (T.L 0x2b44b912f44a910ec7ae10e87af12e84bf12a84)))) (T.N (T.N (T.N (T.L 0x3c57ed3ee498b619cf8b722cd498ad8f9e4ba4fbd3e040a925a4fd93398fb73edc9601ec004a23fcc) (T.L 0x6337e0c0b933572c372e47c310889704a40fc331193b9274165466819504a80)) (T.N (T.L 0xd890b4dd841c964b8824c063225ced2d188672f79dce886244d7678bc141a0a4229ad2be2711fb72cee26e49ece8887dcce055bd2af248156a4afc9) (T.L 0x2b43b90ef43a90cec6ae0ce86af0ee83bf0ea83))) (T.N (T.N (T.L 0xc964da3ad481a3980ee522409259e81f05bbd49082a94a105c46c64c2624de3446e64d900cc1c) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2d4ce50f94ab48ed4ae48e94af4ae92bf4aa92) (T.L 0x325027149c21b09725a3256da2163350b84d190de826c5612cb09b2272d68160f50291dac33e59a43c472313b3249829d0db833b5912577826439f0dbc33a5a683ba1f3d62a1da83))))) (T.N (T.N (T.N (T.N (T.L 0x390ce41f86fe19ec6fb19e86fa1ae897f1bfc6) (T.L 0xc90fe060623d88b8273438e51f069734a41fc1acc96e3fb8f7a3f283cf0ca81)) (T.N (T.L 0x3643e080641798cd41198ce153582941f083e17f083740ec52013bc4402afc4) (T.L 0x2b42b90af42a909ec8ae09e88af0ae82bf0aa82))) (T.N (T.N (T.L 0x12c6a40eb45f917d85de1638c3d2d0833e1bf45733cb8cee30e90da14e860a40fc6) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2cbce2df85fe15ec5fb15e85fa173cb7f17fc5) (T.L 0x4b23e05a71e9c2cd526c26d09f058339ac2fc16dc29d0a642b50a7c29a09a82)))) (T.N (T.N (T.N (T.L 0xf913d84cd45d84de11c4d791278b3d47f443747dc49004692da1140edf12fc6) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x391ce45f84fe11ec4fb11e84fa133d17f13fc4) (T.L 0x324f6c2f2476315c8e091c187f23b718461f793493ce164d4f8c5682cf471609084be292168c16cc5622cdc773391106650e97))) (T.N (T.N (T.L 0x2ccce30f8cfe30eccfb30e8c0a333cc3f33fcc) (T.L 0xd213e0cf23334d18131d73d3458f9705ac1fc331047356741453e6819505a81)) (T.N (T.L 0xf837c8dcd54c8dce10d0f38367903d57f0d7b3bccd60206904a11415cf10fc4) (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3e42ce40f42fd08ec2fb08e82fa0b3d03f0bfc2) (T.L 0x4b14247062fd8bcd1e2c38e20f471614ac3fd1cecf2e23b883a3e3c38a0ca83)) (T.N (T.L 0x722fe07f21d78ccd40c87ce28e07810df0b7e27f07732dec92013bc48046fc4) (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7))) (T.N (T.N (T.L 0x6c2a40ab05ac0fd82de09e42bc0e0417e0aa033708642dd08d421a09e82f509fc2) (T.L 0x38fce3df85ab0dec5ae0de85af0ee83bf0ea83)) (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0x2d06b43a7169c3b90fb418e1af43832af41a90edc32e07b817a2cbc1ef06fc1)))) (T.N (T.N (T.N (T.L 0xf9129c0cd45d84ed09c4679127893d47f442602980d00468d2f0940aef0afc2) (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8)) (T.N (T.L 0x391ce45f84fe11ec4fb11e84fa133d17f13fc4) (T.L 0xf813d81cd38c91de05f044247f0402453113705ec10c47dc11a05e81))) (T.N (T.N (T.L 0x2b40b900a40a900b80ae00bc0af02e802a02a80) (T.L 0x9182cecd18c92cd04f46424bf4602493123b39b830c4bececa05bc3)) (T.N (T.L 0xf81bc86cd4cc86ce10e0b381a7903d4ff067b2bcc6e0246904a11413cf10fc4) (T.L 0x3e41ce18f41fd04ec1fb04e81fa073c63f07fc1))))) (T.N (T.N (T.N (T.N (T.L 0x361ab47a7096c7b91d9c79b09b47c132f476b0aa47b709b8210066824039a82) (T.L 0x2ce8b38aceab38b8eae38bce0a3a28e2a3aa8e)) (T.N (T.L 0x399ce65ac7ab1db87ae1dbc7af1ee876a1ea87) (T.L 0x2d16b07a34bc99b81fb458e75a079716f45a81dcd92e17b854a74bc5ef16fc5))) (T.N (T.N (T.L 0x2b42b90af42a908ec6ae08e86af0ae82bf0aa82) (T.L 0x79e0947d955e5735176566c1342cb0a86175123d4458cfd4630af773dd5c532681)) (T.N (T.L 0xe5b8d209caf2702cf892a24846277968b41e5b385d249862ac978e432cf2928a482e40ecf3353b90f372c102f4028f2043bd02a42fd0) (T.L 0xe12a4ca27152ccf83fc8f0e53b10b8408d09b1738c2420e0f7c49ac53e30092c83c985b715b853b311169914945b515bc50f52685)))) (T.N (T.N (T.N (T.L 0x16c06701ac05601b805901bc05a019406a01540) (T.L 0x390b9c2db0927449c45841490a71260b67322414955e544d5f9d1bd75a08422108abe132169d32dd12656dcc2612216bb78944)) (T.N (T.L 0xd84e7136c321d64b6024a062ae14ed262d267266c88b358536d227896852f498331f90be3521cb724ed87b40b8d8873dcad04d2900a3441b7f40a8d) (T.L 0x39156c5dc299d36d4ed939e4df104240f455617f4573402183a156853f17fc5))) (T.N (T.N (T.L 0x2d1a901ed1b4c5bc050852918a42a806f86192acc32e18b825150bc6ef1ae862a18a82) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2d0ce40f90fe40ed0fb40e900a433d03f43fd0) (T.L 0x2c5a4b5cd851b17c56f843d85216fb0f32422ccde16e43342ba0fbc3d092fc40090a90e109c42b88f19173103340210f714d45df14a83))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2ca8b28acaab28b8aae28bca0a2a28a2a2aa8a) (T.L 0x8d02b0aa70bd83b82a240790ef0a9709f83a828dc3190f743350e3c08a01fc3)) (T.N (T.L 0x366c35b0b5d79bcd6d19bde6d35b8114f5b7e2ff5b7b49ecb101bbc78072fc7) (T.L 0x2b40b900a40a900b80ae00bc0af02e802a02a80))) (T.N (T.N (T.L 0x2d349c736447911e93c4e09302d0213fb4dcd33793ce30615861f2d0cb33516bd36042fd334568c253187b1a2096613edfe00ac022f37bcd) (T.L 0xb4f8d3f493724e84cf131713524eb42ec348cded092553840e0c8e0af0d290af425418767b3344510490d59f55abc2)) (T.N (T.L 0x4e47e46f618391ed7fb0f233f7862415e468e1e3a0c152f0f7c5a0cf2b1dac4be8630fc83b88fb33db844461dc67058ea16f103d18a1ca87) (T.L 0xb17cb498d149c906502ce21422498915188de622cf38852488e3f2ce2925a04be3d220b31d8a02e3cece3347b8ff388bcfef3f3ce2a3efcf)))) (T.N (T.N (T.N (T.L 0xf91fd87cd75d87de1dc4f791e78b7c27f473b6bdc7d004697da1d415df1dfcd) (T.L 0x3d07dc1f35e460449d760a243386ad83db3cf687c34582fc41f68d924983b70cdc22558d4f4a07fc9)) (T.N (T.L 0x4e842c4dc244a61c9b2e38e49f0f423df87ab47f87733c21e7a1c2847f1ffc7) (T.L 0x361a7845b0b36042490627d819842e1123499c876066c5384b9c8684705a834a0cb7e0711a8c4adc837046417b04ec18884892dd067c81a05e81df05fc1))) (T.N (T.N (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd) (T.L 0xb41234e1e66904f23484c314cc4ddc93b0632362c8cd0b398341ce0d92875118130ac8fc3408dfd0a450c41f88c3337ccdc524d58ca0b3c2)) (T.N (T.L 0x2c6572652e14b1fe50f83fc8f219bb46323e6c6ce1f39c3427a46bd19096fc3c08fab12108c4279862e8730f333c20ff33d2a1cf1efc4) (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf))))) (T.N (T.N (T.N (T.N (T.L 0x3e47ce68f47fd1cec7fb1ce87fa1f3da3f1ffc7) (T.L 0x1b18254a71bd86cd533467918f54832ca41fd50dc6191b7463518686cf18a81)) (T.N (T.L 0xd862718d839c933668248062225aed2e2d5672f79bce758584d6e78bc139a0a4229acfbe2711eb72cdda6e3decc888bddad059bcfaf2481d6a3efc9) (T.L 0x27156d8ad0bb58b8259d8b909e58b615b45683ea098c54985b715b855909bc56f29682bf0aa82))) (T.N (T.N (T.L 0x6c7a41024fad3fd87de1de47bd3d0877e1ea4f371c647dd1cd471a1de87f51dfc7) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2d1ce44f91ab3ced1ae3ce91af3ee8fbf3ea8f) (T.L 0x9c44e8ab0fa70b34eb84ae0f324779f9b11b44e848f4ebc3f0916b12a0f0247f933c4610bc472312b324984b7133113344211a6089441f7da84)))) (T.N (T.N (T.N (T.L 0xf937d8d8941d8ded1ce1879367912943f4d3b83dcd900469d2f1d419ef1efc7) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90) (T.L 0x32587855b11270eb15a3569c3895ae159b5d9ce761379e716b9cec12f05b1609092290b11b483edce260c6452e08ec4446aee2dd167ce1a14bc2df14a82))) (T.N (T.N (T.L 0x3a0ce81ac8ab21b88ae21bc8af22e886a22a88) (T.L 0xac23ca0b820ca09b05a084282a08565d3207381b810c83ce09f05bc1)) (T.N (T.L 0x324bc62cd8b4b25717a329497215b34bb84d18bde722cc6138b0ab22b2d28158f4b2b44acf3e4af91c47e313b328dcb2e44b8f3b491217773b919f20bcf3a4a6888a473d22a44a8f) (T.L 0x2b43b90ca43a90cb83ae0cbc3af0ee832a0ea83)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3666b45a7156c9b915d89de25e49c12ef457e4aa45b715ed210037c9403dfd2) (T.L 0xc6041810e6b709cd548d8ce68e18b2612417c4bf099d2b898734864059006806f01680bf1aa86)) (T.N (T.L 0x390af82c399982b358126f3888b47399495c71b2c30e15865a0447c2cf883e66ac5be17215b330dd83b2111b3356b8570206979f5ce88af16e85bf16a85) (T.L 0xb161b0763446c1091171fa707d81ec1e6cade073951858e089e2a056bc1df813d07f418c46dca37046417b0511ff704d411a05e81df05fc1))) (T.N (T.N (T.L 0x2d2ce48f92fe48ed2fb48e920a4b3d23f4bfd2) (T.L 0x3859c90ab4cad369cccd0b2c28e68ac6a934092c848eda2e68b86ca08bc6cf08a86)) (T.N (T.L 0x31964e82b0da337b0cb832e0d324f7978b1e3876832f0cbc370932b1ea0d024ff883c4e10ac472314732f894b353313334c213a23469f1f5ca87) (T.L 0x2d3ce4cf93ab34ed3ae34e93af36e8dbf36a8d)))) (T.N (T.N (T.N (T.L 0x2cf8b3cacfab3cb8fae3cbcf0a3e28f2a3ea8f) (T.L 0x39099c27607930d2de093018ca33e609672e2401874e174952483684af09970a5c6be032179d2c98d624adc2b33e2176608e9e)) (T.N (T.L 0xd879b13d829c944b76b56a759906dc2a6d623577988b3861e3832388c12af0b832dac5be3b11b7352cd06e15ec7446a8909011bc5fa1c8156a15fc7) (T.L 0x2d08b40ad0ab40b90ae40bd00a422902a42a90))) (T.N (T.N (T.L 0xad0e9c3b90d9c39b0d2596d0e799bd0ea43b70e983e0086999f0d4079a0efd2) (T.L 0x39ece79ac4ab11b84ae11bc4af12e846a12a84)) (T.N (T.L 0x39dce75ac3ab0db83ae0dbc3af0ee836a0ea83) (T.L 0xac0e9c4b80d9c49b11a034276a03027531db710b8d0c769849f10bcd))))) (T.N (T.N (T.N (T.N (T.L 0x3677e49f6256c9cd39d89de25e499418f4e7e3bf493b5dece1007bc8807afc8) (T.L 0x2d1ce44f91fe44ed1fb44e910a473d13f47fd1)) (T.N (T.L 0x39dce75f89fe25ec9fb25e89fa273dd7f27fc9) (T.L 0x2d0be09a70fc9dcd7bb428e85f09970af42fc25ed52e0bb827a54bc2ef0afc2))) (T.N (T.N (T.L 0xa403c445256e00cd2624d4624e04715619fbc0251b2934f49d92cdc9dd2dc072f23c04) (T.L 0xd82f4998708d8cc913d0ba70084d6416605dc2c499461a6c1b901c49242861f714d2469e06d80941604d3d30586c42611f8c21316b700cd2c531d55)) (T.N (T.L 0x786f24727212c9ac41720a343c95cd1e2cace273981850e0c8e2a0543d1dac57e2ff8b8c40dc77354b8d6e15120f35529f4a25bc5cf25a85) (T.L 0x4e86b43ec348cd2c36d826d09a058335f95024ff95b70821f4f86bc37f57fd5)))) (T.N (T.N (T.N (T.L 0x2cfce3df88fe21ec8fb21e88fa233cf7f23fc8) (T.L 0x2746b46a71ae466d46d86bd1a5c42b44a41a91a105b718b9165333c22a44a81)) (T.N (T.L 0xac1bd88b819d888b14e157922797bc1aa063b67dc8602c6978f154148a14a85) (T.L 0x3e42ce6cf42fd08ec2fb08e82fa0ae863f0bfc2))) (T.N (T.N (T.L 0x7850e4a1e63c50a71485b3154c50892734a46722c7ce23396241935c8627055816cac7a914043fe4a10c841b98b7772985d00ad454a233c8) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2cdce34f8dab14ecdae14e8daf16e85bf16a85) (T.L 0x3492390eb05f60bb0bb82ee05323779a8b3238c682ef0bbc1708d2b32a050237f433c36107c459318732b994b75330d333420df70b6941f68a8c)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca) (T.L 0x4b23e0a522bc8acd333888e4cf4c1620a41fc28ed32e4fb933a4d288cf20a81)) (T.N (T.L 0x4b1fe0ca333c8ccd433878e45f0f2b38f87fc31ccf6e1bb863a45bc6ef1afc6) (T.L 0x2ccce30f8cfe30eccfb30e8c0a333cc3f33fcc))) (T.N (T.N (T.L 0x138da40eb47f91fd87de1e3903d460443e37f473b40b90ee40e90da1e3d00a40fcd) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x391ce45f87fe1dec7fb1de87fa1f3d17f1ffc7) (T.L 0x2d13e07a70fc91cd4fb448e2df07833af44fc1decf2e13b847a3cbc4ef12fc4)))) (T.N (T.N (T.N (T.L 0xf91a9c2cd55d86de19c4b791a78a3d57f46260a9829004691da1940edf1afca) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x395ce55f86fe19ec6fb19e86fa1b3d57f1bfc6) (T.L 0x360d2d21b05631cd84ac3a8cef61224867237926134e154d4b8c72922f058314583be252158c1ecc72622dc83711110664cd44))) (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0x92fc8dcd2cc949b04f4b4253f4b02513147335b810c53ccd9f05bc1)) (T.N (T.L 0xf82fc8bcd50c8bce18e0f382e7903d53f0b7b3bccb60146904a1940dcf18fc6) (T.L 0x3e44ce2cf44fd10ec4fb10e84fa133cb3f13fc4))))) (T.N (T.N (T.N (T.N (T.L 0x3617e47f6156c7cd39d87de15e479421f0b7e17f473715ec510037c58045fc5) (T.L 0x3e44ce3cf44fd10ec4fb10e84fa133cf3f13fc4)) (T.N (T.L 0x38ece39f87fe1dec7fb1de87fa1f3ce7f1ffc7) (T.L 0x1b0fe07a70e9c1cd3e6c16d05f072b31ac1fc1edc19d06641b5067c19a05a81))) (T.N (T.N (T.L 0x3e45ce34f45fd14ec5fb14e85fa173cd3f17fc5) (T.L 0xc90c2490b2fc8dcd266c06d00f49972dac0fd25ecb9d026407a2e7c09a01a80)) (T.N (T.L 0x4b1fe09a327c89cd373878e38f4d8330f87fc24dcd2e3bb8e3a39287cf1cfc7) (T.L 0x2b41b906f41a904ec3ae04e83af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82) (T.L 0x9318248f22a2486d272d129225c42910a40a92344a7328b84452fbc42a10a80)) (T.N (T.L 0xac228c8b8208c8de28d0b2c2278dbc22a08b322888d02868d6f1d40aef1efc7) (T.L 0x2c88b20ac8ab20b88ae20bc80a222882a22a88))) (T.N (T.N (T.L 0xad1a9c6b9199c6ed14e0b6d1a78ebd1aa46b71a986e00c68e2f15410ef16fc5) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x390ce41ac6ab19b86ae19bc6af1ae866a1aa86) (T.L 0xac1bc90b818c90ed0da064242a0602413107b30b810c43ecc2f0cbc1)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x361424ef614243cd38c92cd0ce12c130f4ebd13f4e3715ec510273c38072fc4) (T.L 0x2d2ce48f92fe48ed2fb48e920a4b3d23f4bfd2)) (T.N (T.L 0xe597841c8c4b59c900b256c8ed67358677e1997c40ad64243f480230f0c4831ccc2665cd07b54b963a58bd6da20289) (T.L 0xb167608272c6c2ad29608a70a9c1dc226ca9b06e401850e099e2a0546819ac1bd02a408c8adcab7067416e0511ea606d419f05bc19a05a81))) (T.N (T.N (T.L 0x3e45ce64f45fd14ec5fb14e85fa173d93f17fc5) (T.L 0xc90be4c0603d8ccd433428e68f50972dac7fd30eda6e2fb8b3a6b282cf09a87)) (T.N (T.L 0xe42de0c3667e53f833c905e7f348cd64c90ce5b1c87c33f0cc35efa18428dd9f3434084f5b3d6bf84010) (T.L 0x2b41b906f41a904ec2ae04e82af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x3e44ce3cf44fd10ec4fb10e84fa133cf3f13fc4) (T.L 0x274024df23e24d6d432dc29360c82b48ac7a9376573b70b92452e2872a48a87)) (T.N (T.L 0x361c6c4360ad22d2e3ad529d4a337b5f67237981871e544d634cb6842f488331ad6be1921d8c32ccc6242dc8b33511a6665e96) (T.L 0x2cd8b34acdab34b8dae34bcd0a3628d2a36a8d))) (T.N (T.N (T.L 0xac1fd84b81dd96de12f074272a07565131c3711ec40c73dc41a11e84) (T.L 0x39cce71f8bab1decbae1de8baf1ee87bf1ea87)) (T.N (T.L 0x4e8e9070e8f70b2340d1c2c42c906832f0c7e5bf962842cd0b0193e3a0190157f5bfd6) (T.L 0x1b09c6289c01b01714a319494214fb09b82518ade6f7a46120b06b21b2d1814ef092908a413e46f824886321b3189802e08b813b451203357b822f08bc13a47bc2ba0b3d12a08a81))))) (T.N (T.N (T.N (T.N (T.L 0x360ab44a7016c4b9119c49b01b44d422f446b02a44b701b80102a6804035a80) (T.L 0x39bce6df88fe21ec8fb21e88fa233db7f23fc8)) (T.N (T.L 0x395ce55ac4ab11b84ae11bc4af12e846a12a84) (T.L 0x1e6eb04a707d88b8137888e5da049705acba810ed72e5fb973a5f688df21a8b))) (T.N (T.N (T.L 0x2b40b902f40a900ec2ae00e82af02e80bf02a80) (T.L 0x4b22b4b0b48197b92f3888e42f4b1620f88a92ded22e43b907a49288cf20fc8)) (T.N (T.L 0x36124e46b0fac2e8cf8b163858e54ac5a82c0974c76ccb2e54b858f14bc58a14a85) (T.L 0x139df94bd890e5f348cd5918832473974922d923d220d53e5ff49c3472158c1ecc5e648dc87a4ee8bbf2ea8b)))) (T.N (T.N (T.N (T.L 0x2cd8b34acdab34b8dae34bcd0a3628d2a36a8d) (T.L 0x930eb0da336e0d492ec8dbc360c66b21f90a83465ab335b886523bc86a22fc8)) (T.N (T.L 0xe4227086c29c8f4b66b18a360c52ed18492671b7948b3061a4d52786c14af468329ac5be33218b71acce6e15ec7886288e6045bc5fa1c8186a15fc7) (T.L 0x2ce8b38aceab38b8eae38bce0a3a28e2a3aa8e))) (T.N (T.N (T.L 0xad0e9c3b90d9c3ed08e126d0e795bd0ea43b70e983e0086952f09407ef08a80) (T.L 0x2d0ce40f90fe40ed0fb40e900a433d03f43fd0)) (T.N (T.L 0x399ce65ac3ab0db83ae0dbc3af0ee836a0ea83) (T.L 0x12d33906b03f247b49b926e0332677969b26789e926f49680d0992b2aa030267f413c66106487231c731f989b7273193364319f3452931f58a8a))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x4b17e08521bc88cd2b3858e44f4a1614f85fc20ed12e47b913a45285cf14fc5)) (T.N (T.L 0x7237e0af22978ecd4cc8ace30e0ac115f0d7e1ff0a7335ec72013bc4401afc4) (T.L 0x2cace28f8afe28ecafb28e8a0a2b3ca3f2bfca))) (T.N (T.N (T.L 0x138ba40ab05f8141909b05b417c160436b07f057b3a7419905e8e9f05bc1fa39a81) (T.L 0x391ce45f85fe15ec5fb15e85fa173d17f17fc5)) (T.N (T.L 0x2c7ce1cf87fe1cec7fb1ce870a1f3c73f1ffc7) (T.L 0x2d0fe45a70bd85cd47b438e24f518332f43fd15ecd2e0fb837a34bc3ef0efc3)))) (T.N (T.N (T.N (T.L 0xf913d848919d84de11c497912787291bf447b2fdc4d00c690da1140cdf10a81) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c68b19f84fe11ec4fb11e84fa122867f13fc4) (T.L 0xf813d83b8188c6de0df04831bf04021a306370dec3081bdc31a0de83))) (T.N (T.N (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81) (T.L 0xd210249f22f34918131d23d265c56b15f91fd27104732db8565173c36a16fc5)) (T.N (T.L 0xf827c89cd3cc89ce10e0d38267933d3ff097b33cc9e01c6934a1140bcf10fc4) (T.L 0x3e43ce24f43fd0cec3fb0ce83fa0f3c93f0ffc3))))) (T.N (T.N (T.N (T.N (T.L 0x3647e49f6256c9cd45d898b19e49c12cf512b1bf493b40b8610022868058a86) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x391ce45f89fe25ec9fb25e89fa273d17f27fc9) (T.L 0x1b0fe09a70e9c2cd526c26d09f099711ac2fc26dc29d0a642b50a7c29a09a82))) (T.N (T.N (T.L 0xb4ae1109caf12d7935e3b7158928495674b387712c61a3836c84d454f53c234f877e22ac6be1a11ac836cc4374cec77b21115ae192877a22bc6cf1ee86bf1aa86) (T.L 0x3851c90eb08ac194939b027806d01ac0a8180994c64ed49d01b809f01bc09a01a80)) (T.N (T.L 0xad1a9c6b919d88de2124f792278fbd1aa46b71a986d01c68fda21407df20fc9) (T.L 0x2b42b90af42a908ec3ae08e83af0ae82bf0aa82)))) (T.N (T.N (T.N (T.L 0x5b5c38fed27352672738f495ed898e23a49bd26040fd28750e626dc937492864f428003f3ffcf) (T.L 0x931424cf23e24c2c232d829310869704a40a933456735a741652e6819504a80)) (T.N (T.L 0xac328ccb8308ccde592502c32790bc32a0cb33288ce0546906f25416ef26fc9) (T.L 0x2cc8b30accab30b8cae30bcc0a3228c2a32a8c))) (T.N (T.N (T.L 0xad169c5b9159c59b152516d16791bd16a45b716985e00c6919f1540a9a15a86) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x397ce5dac5ab15b85ae15bc5af16e856a16a85) (T.L 0xac17c97b814c97ed0da05425ea05025d317735cb820c5fcd72f0cbc2)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3606b43a70179db90cc989b0135dd41ef436b02a43b701b80101a6804031a80) (T.L 0x398ce61f87fe1dec7fb1de87fa1f3d87f1ffc7)) (T.N (T.L 0x3857f910396dc7b354236f784ce733964954b1b2c25e44d37b0477c20f863e5aac3be0f20eb325cd23b1a2197712b8370186959f54e86af0ee83bf0ea83) (T.L 0xe5e4e4eb05ac0c187de1f6c78e65acaa80c0964c74dd82e65b8ada1dbcadf1da8a))) (T.N (T.N (T.L 0x2b40b902f40a900ec1ae00e81af02e80bf02a80) (T.L 0x4b1eb4aa724199b92b3878e3ef4a161cf87a929ed12e3fb8f7a45287cf1cfc7)) (T.N (T.L 0x36114e42b09ac296d48b0e3838e58ac3a8280994c7ecca2e58b838f0cbc38a0ca83) (T.L 0x139ff9441970e67347cd5d1873243399491ed913d1e0d63e67f06c3432168c16cc3e644dc77a4ae8abf2aa8a)))) (T.N (T.N (T.N (T.L 0x2cc8b30accab30b8cae30bcc0a3228c2a32a8c) (T.L 0x930ab0ca332e0c492ac8cbc320c46b1df8fa83065bb331b87651fbc76a1efc7)) (T.N (T.L 0xe41e7076c221d5724eb13a34cc51ed1049167137948b2c61e3826784c146f448321ac3be2d21bb712ccd6e0dec5446288d6019bc3fa1480e6a0dfc5) (T.L 0x2cd8b34acdab34b8dae34bcd0a3628d2a36a8d))) (T.N (T.N (T.L 0xad0a9c2b9099c2ed04e116d0a796bd0aa42b70a982e0046962f05405ef04a80) (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf)) (T.N (T.L 0x39ace69ac2ab09b82ae09bc2af0ae826a0aa82) (T.L 0x12d24e6eb02f243b06b81ae02326b7978b22388681af06680909a2b22a02026bf893c6a104c45631c731589c3b4b31a336831af3412921f5ca88))))) (T.N (T.N (T.N (T.N (T.L 0x366eb47a70d6c7b91d9c79b0db47684af476b0ea47b70db8310026838069a83) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x39bce6dac7ab1db87ae1dbc7af1ee876a1ea87) (T.L 0x1b16b07a7169c2b81e6c26d09a074225ac2a81edc29d0a642b50a7c29a09a82))) (T.N (T.N (T.L 0x2b43b90ef43a90decbae0de8baf0ee83bf0ea83) (T.L 0x3245ac23d940916e0876526c0383cb0fd37350bbc220cfa82230ff77bdd4e54e680)) (T.N (T.L 0xad229c8b921d8bde2d255792e795bd22a48b722988d028695da2d40adf2cfd1) (T.L 0x2b42b90af42a908ec5ae08e85af0ae82bf0aa82)))) (T.N (T.N (T.N (T.L 0x3e46ce54f46fd18ec6fb18e86fa1b3d53f1bfc6) (T.L 0x632c24df23f34d2c2f2d93d350889704a40fd3744f733e741454e6819504a80)) (T.N (T.L 0xf837c8dcd54c8dde3ce1438367963d57f0d7b47ccdd03c6966f4540fdf3efd1) (T.L 0x2cdce34f8dfe34ecdfb34e8d0a373cd3f37fcd))) (T.N (T.N (T.L 0x1b1a900de1b8c5bc020456b2ca43a801f469d2ecc41918b83593c686df1ae8b6a2ca83) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x3e4fed2f35a12499cb67226cb793ed8b9e23a4bbd2d094fc31a4b4c5398bb72ded0902ac099f2ffd1) (T.L 0x1b106340d921e4971aa32549a213bb10cd75192de6379d6128b09b2272cc813af102914a422912f85c469317b326cd02e14b822e1111a7763b852f14bc22f13bc5ba16e842a14a82)))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x2cc8b30accab30b8cae30bcc0a3228c2a32a8c) (T.L 0x8d06b0c0603d84b8322417912f0c970ef43a830dc42e0fb8335123c18a06fc3)) (T.N (T.L 0x365c3570b51797cd5d197ce29357c12cf573e2bf573b50eca2027bc98062fc9) (T.L 0x2b41b904a41a904b81ae04bc1af06e812a06a81))) (T.N (T.N (T.L 0xf92bd8acd51d8ade28f54c25bf4a011131d3751b850c5bdca6f21bc5) (T.L 0x3e44ce58f44fd10ec4fb10e84fa133d63f13fc4)) (T.N (T.L 0x394ce51f8afe29ecafb29e8afa2b3d47f2bfca) (T.L 0xf82bc94cd58c94ed09f0ac253f0a025131b3758b800c53cd42f08bc0)))) (T.N (T.N (T.N (T.L 0xf927d89cd39d898b1525479267943d3bf493b4fdc990006948f154118a14a85) (T.L 0x3e43ce54f43fd0cec3fb0ce83fa0f3d53f0ffc3)) (T.N (T.L 0x2cece39f89fe25ec9fb25e89fa273ce7f27fc9) (T.L 0xf8269c0cd54c8e9b01f09c23bf09023b20eb701b80083a9809f01bc0))) (T.N (T.N (T.L 0x393ce4df88ab15ec8ae15e88af16e85bf16a85) (T.L 0xac17d83b814c93cd0af05c24ea05024d31c370dec30c4fdc3ca09e83)) (T.N (T.L 0x3247c61cd871b1d719a3194992143347b83d187de4b79a612cb06b21b2cd8140f476b28f893e36f8ac46630fb318dc76e28ec93b35119774bb8ada20e893a377c8ba2b3cd6a28fc9) (T.L 0x2b40b902f40a900ec2ae00e82af02e80bf02a80))))) (T.N (T.N (T.N (T.N (T.L 0x3e45ce70f45fd14ec5fb14e85fa173dc3f17fc5) (T.L 0x8d082530607d84cd4e6c06d00f538321ac0fd4cdc49d0264035127c09a01a80)) (T.N (T.L 0x367035c0b6579ccd7119cce2935cc12cf5c3e2bf5c3b64eca2027bc98076fc9) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0x6c5a40eb4af92bd85de15e453d650857e17f4a3714645dd14d451a15e85f515fc5) (T.L 0x3e44ce68f44fd10ec4fb10e84fa133da3f13fc4)) (T.N (T.L 0x399ce65f8afe29ecafb29e8afa2b3d97f2bfca) (T.L 0x324b270cd8b4b1d71fa3196d6215334bb83918bde6e6c36120b06b21b2d18150f4b2b48a413e46f92c46230eb31adc32e48b813b4511f776fb922f48bc13a47bd28a4b3d12a48a81)))) (T.N (T.N (T.N (T.L 0xf927d89b935d89ed15c5279267997c33f497b57dc990046992f15417ef16fc5) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x2cfce3df89fe25ec9fb25e89fa26e8d7f27fc9) (T.L 0xf8269c1b835d8c9b05f09c23ff09023f20fb705b81083e9819f05bc1))) (T.N (T.N (T.L 0x2d0ce40f90fe40ed0fb40e900a433d03f43fd0) (T.L 0xf843c90cd48c90ed10f52c243f1002432107354ecc0843cd02f10e8c)) (T.N (T.L 0x3248c620d884b1971ea31d6d4215b348b845188de6379f612cb07b21f2ce8158f486b28f893e3af8ac46e311b31cdc86e28ec93b3911e7763b8a4a24e893a3b3c9ba2b3ce6a28fc9) (T.L 0x2b41b906f41a904ed2ae04e92af06e81bf06a81)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x366eb45a7156c5b9159c59b15b45c132f452b1aa45b714b8610026858068a86) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x39bce6dac5ab15b85ae15bc5af16e856a16a85) (T.L 0x1b12b05a7129c3b8166c36d0da05421dac3a816dc39d0e643b50e7c39a0da83))) (T.N (T.N (T.L 0xb4b93089cbf1317965b2b719892c499461f3887130d1f7929842d449f12c25cf887e26ac6be1b11f4c758827b40ec87b25119ae192887a26bc6cf22e86bf1aa86) (T.L 0x3244ac1bd930912e06764e6c03844b0bd373509bc1858ca81a30bf77fdd3c532680)) (T.N (T.L 0xad1a9c6b919d89de252547926794bd1aa46b71a986d020694da25408df24a8d) (T.L 0x2b43b90ef43a90cec4ae0ce84af0ee83bf0ea83)))) (T.N (T.N (T.N (T.L 0x394ce51f8bfe2decbfb2de8bfa2f3d47f2ffcb) (T.L 0x6327e0bf24734f2c272d87c2d0869704a40fc2f451734674165326819504a80)) (T.N (T.L 0xf83fc8fcd50c8fde44e13383e7953d53f0f3753ccf60286952f71411df45a8d) (T.L 0x2cfce3cf8ffe3cecffb3ce8f0a3f3cf3f3ffcf))) (T.N (T.N (T.L 0xad342d4b934c98ce2ef4dc262a4d026131e7b45b860c63ed16f25bc6) (T.L 0x29c0b902f40a902dc0a602d40a502e80bf02a80)) (T.N (T.L 0x3e51ed2735a12499c9671a6c97946d899e1ba49bd25093fc39a494c4f989b724dda9022c079f26a8d) (T.L 0x1b0ac6489c21b0971aa31d49a2143b0ab829192de5e2cc6120b07b21f2ce8142f0a2910a433e3af84c469316b31c9822e10b833b3911a775fb842f10bc33a3bbc4ba133ce2a10a83))))) (T.N (T.N (T.N (T.N (T.L 0x2c78b1cac7ab1cb87ae1cbc70a1e2872a1ea87) (T.L 0x8d0ab0706128c7b81e2428e3ef079728a41a81ecc76e37b8d7a363c28a08a81)) (T.N (T.L 0x36403500b39790cd41190ce313502940f507e23f503b39ec82017bc5401afc5) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0x138ba40eb480923c8dce2e3893d210833e2ff487334b89ee252912f263c90a46fc9) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x2c8ce20f88fe20ec8fb20e880a233c83f23fc8) (T.L 0x1b0fe08a70fd83cd3f783790cf4f8331f83fc20dc3190f743350c683df0dfc3)))) (T.N (T.N (T.N (T.L 0xf917d858919d85de15c4a7916788291bf457b2fdc5900468eda15404df15fc9) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x2c68b19f85fe15ec5fb15e85fa162867f17fc5) (T.L 0xf8168c6b8188c6ed0df05831bf05021a306b319eca081a8862f0d28a))) (T.N (T.N (T.L 0x2c9ce24f89fe24ec9fb24e890a273c93f27fc9) (T.L 0xd216b44a712e441816d84bd1058d9705ac1a913105b71274145366819505a81)) (T.N (T.L 0xac13c8ab810c8ace15a04c22aa04022b20a7b30ec5082bcca4a14e85) (T.L 0x2cace29ac4ab11b84ae11bc4af12e846a12a84))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x3656b45a71579cb91519cce1d35cc126f453e1ea45b714ec710233c74030fc7) (T.L 0xb4ad2209caf120180090a60b892848b460b3427120d1d383a18f810cf50c238a403d0bf42be19214c83adcf3b589803b0a212fb0b2823a0be82cf0ae863f0bfc2)) (T.N (T.L 0x3856f840395ec7b352236b388ce773954950b1a2c28e10b27a0443d48f883e56ac5be17210b328dd23b222173342b8570206949f50e88af16e85bf16a85) (T.L 0x38534b24244ac141849b067816d05ac1a8140954c72dc19d05b819f05bc19a05a81))) (T.N (T.N (T.L 0x393ce4df87fe1dec7fb1de87fa1f3d37f1ffc7) (T.L 0x1b0be07a70bd82cd5f7827909f079729f82fc1cdc2190b7423508682df09fc2)) (T.N (T.L 0x1e6fe47a71fd87cd4e2c58e55f098344ac5fd1cdd32e57b953a563c58a14a85) (T.L 0x2b41b906f41a905ec9ae05e89af06e81bf06a81)))) (T.N (T.N (T.N (T.L 0x2cc8b30accab30b8cae30bcc0a3228c2a32a8c) (T.L 0x930eb0ca332e0c2c1ec8cbc325c2290af42a830659b330b82452bbc22a0afc2)) (T.N (T.L 0x36192d1cb549311c91ac468d1a33624723437921864e1a382a484291df0f832508abe2d21a8c26cc9261dccfb33621e664ce98) (T.L 0x2cd8b34acdab34b8dae34bcd0a3628d2a36a8d))) (T.N (T.N (T.L 0xad0e9c3b90d9c39b0d2556d0e795bd0ea43b70e983e51c6959f0d4189a0efc7) (T.L 0x399ce65ac4ab11b84ae11bc4af12e846a12a84)) (T.N (T.L 0x398ce61ac3ab0db83ae0dbc3af0ee836a0ea83) (T.L 0xac0e9c4b80d9c49b11a034262a030261318b710b810c629849f10bc1))))) (T.N (T.N (T.N (T.N (T.L 0x38fce3dac5ab15b85ae15bc5af16e856a16a85) (T.L 0x8d0ab05063bd8eb8162428e49a058318a41a814ed22e4bb923a4a3c28a08a81)) (T.N (T.L 0x723ab45a7156c5b9159c59b15b45683af453e22a45b714ec8201e685402afc7) (T.L 0x2b42b908a42a908b82ae08bc2af0ae822a0aa82))) (T.N (T.N (T.L 0x138ca40eb48f923d88de2238f3d420443e33f483b3db86ee18e8f6f1a3cf0a3efc6) (T.L 0x29c1b906f41a906dc1a606d41a506e81bf06a81)) (T.N (T.L 0x390ce41f88fe21ec8fb21e88fa233d07f23fc8) (T.L 0x2d13e08a70fc90cd4bb448e2df088336f44fc21ece2e13b847a38bc4ef12fc4)))) (T.N (T.N (T.N (T.L 0xf91fd87cd51d87ce19c4b791e7903d53f477b33dc790046904a1940dcf18fc6) (T.L 0x16c06701ac05601b805901bc05a019406a01540)) (T.N (T.L 0x394ce51f87fe1dec7fb1de87fa1f3d47f1ffc7) (T.L 0x360c9c33249d218d840924189f613b1546277916130e144d474c6bc54f498320583be292148c22cc86240dc9371110f6648d44))) (T.N (T.N (T.L 0x393ce4df86fe19ec6fb19e86fa1b3d37f1bfc6) (T.L 0xf81bc8ccd2cc939b05f06424ff0656253137331b810c4fccc9f05bc1)) (T.N (T.L 0xf91bd86cd4dd86de18e0e791a78f3d4ff467b37dc6d03068fda1940cdf18fc7) (T.L 0x3e44ce2cf44fd10ec4fb10e84fa133cb3f13fc4)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))))))
def oAccT : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xffffffffffffffffffffffff) (T.L 0xfffc5fc703ffc807f0bffc6)) (T.N (T.L 0xfc703f1bffc40bffc1fc527f) (T.L 0xfc903f0bffca0fffc5fc713f))) (T.N (T.N (T.L 0xfc803f1fffc907ffc4fc60ff) (T.L 0xfc703f07ffc30bffc8fc42bf)) (T.N (T.L 0xfc803f1fffca0bffc3fc507f) (T.L 0xfca03f0bffc407ffc5fc61ff)))) (T.N (T.N (T.N (T.L 0xfca03f0bffc60fffc7fcd07f) (T.L 0xfdafffffffc963ffc1fdc03f)) (T.N (T.L 0xfffffffff43ffd103f0fffc9) (T.L 0xffffc2fffffffd407f1fffc9))) (T.N (T.N (T.L 0xffffffffffff53ffd3fcc13f) (T.L 0xffffc3fd4ffffd8fff2bffc7)) (T.N (T.L 0xfffffffffffffffffffd24ff) (T.L 0xffffffffffc1ffffc3fd003f))))) (T.N (T.N (T.N (T.N (T.L 0xffffffffffffffffff3bffcc) (T.L 0xffffc4fd507ffd1fffffffc9)) (T.N (T.L 0xfff1ff07ffd5fffffffff63f) (T.L 0xffffffffffc0ffffc2ffffff))) (T.N (T.N (T.L 0xfffffffff07fffffffffffff) (T.L 0xfd7fffffffc6ffffd0fd8fff)) (T.N (T.L 0xfffffffff43fffffffffffff) (T.L 0xffffc1ffffffffffffffffc2)))) (T.N (T.N (T.N (T.L 0xffffffffffffffffffffffff) (T.L 0x7ffc9fcb03ffd01bf0bffc7)) (T.N (T.L 0xfc11ff0bffc647ffcefc303f) (T.L 0xfff43f1fffc527ffc6fff5bf))) (T.N (T.N (T.L 0xffffffffffc1ffffc2ffffff) (T.L 0x7ffc9fc803ffcb1bf0bffc7)) (T.N (T.L 0x1fffc2fc937ffd42bf23ffc5) (T.L 0xfc213f17ffc603ffc1fc323f)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0xfc20ff03ffc407ffc9fc51bf) (T.L 0xfffffffffffffffffffd01bf)) (T.N (T.L 0xfffc1fc51fffd01bf03ffc2) (T.L 0xfcb0ff9fffd6fffffffe967f))) (T.N (T.N (T.L 0xfd517f1bffc81fffc1fd62ff) (T.L 0xffffffffffc1ffffc2fc827f)) (T.N (T.L 0xffffffffffffffffff0fffce) (T.L 0xbffc1fc74fffc853f2fffc4)))) (T.N (T.N (T.N (T.L 0xfc807f73ffd0ffffc2fcb4ff) (T.L 0xbffdbfc303fffffff23ffcb)) (T.N (T.L 0xfc80bf27ffca0fffc1fc433f) (T.L 0xffffffffffc0ffffc2fc743f))) (T.N (T.N (T.L 0xfc523f1bffc903ffc4fc70ff) (T.L 0x3ffc2fff4bffff13f1bffc1)) (T.N (T.L 0xffffc2ffffffffffffffffc0) (T.L 0xffffc4ffffffffffff0fffc6))))) (T.N (T.N (T.N (T.N (T.L 0xfc54ff2bffc00bffc4fc63ff) (T.L 0x13ffc1fc627ffc72ff17ffc0)) (T.N (T.L 0x1bffc1fc703fffffff33ffc3) (T.L 0xfc60bf73ffd0fffffffc913f))) (T.N (T.N (T.L 0xffffffffffffffffffffffff) (T.L 0xfc607f13ffc953ffc2fca47f)) (T.N (T.L 0xffffc3ffffffffffffffffc1) (T.L 0xbffc4fc60fffc727f03ffc8)))) (T.N (T.N (T.N (T.L 0x33ffcafc303ffc80bf07ffcb) (T.L 0xfff37f0bffcf07ffc5fc647f)) (T.N (T.L 0xffffffffffc1ffffc2fc747f) (T.L 0xffffffffffffffffff07ffcb))) (T.N (T.N (T.L 0xfc503f0bffc70fffc8fc913f) (T.L 0xffffc3ffffffffffff0bffc7)) (T.N (T.L 0xfc603f0bffc907ffc5fcb4ff) (T.L 0xfcc03f0bffc80fffcdfc907f))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0xfffcbfc803ffcf47f0bffc5) (T.L 0xbffc1fdc2bffd713f23ffc0)) (T.N (T.L 0xfc50ff1fffc803ffc2fc62bf) (T.L 0xfc437f2fffca03ffc3fc53bf))) (T.N (T.N (T.L 0xfc503f0bffc707ffc8fc913f) (T.L 0xffffc2ffffffffffff07ffc7)) (T.N (T.L 0xfff1ff0bffcf07ffc4fff4bf) (T.L 0xfd11bf2fffc203ffc3fc43bf)))) (T.N (T.N (T.N (T.L 0xbffc6fc403ffd10ff2fffcf) (T.L 0x3ffc2fd517ffce23f37ffc4)) (T.N (T.L 0x7ffc3fc503ffc61ff23ffc2) (T.L 0x2bffc3fc603ffc907f13ffc2))) (T.N (T.N (T.L 0xfff7bf37ffc13fffc2fc827f) (T.L 0x13ffc7fd003ffcf07f0bffc9)) (T.N (T.L 0x23ffc2fc303ffc407f17ffc7) (T.L 0x3fffc3fff6bffff6ff43ffc1))))) (T.N (T.N (T.N (T.N (T.L 0xfd203f0fffcc13ffc8fd507f) (T.L 0x37ffccfc403ffc507f0bffc6)) (T.N (T.L 0x7ffc0fc423ffc90ff1fffc2) (T.L 0xfd007f17ffc0ffffc2fc73bf))) (T.N (T.N (T.L 0x3fffcdfc727fffffff03ffca) (T.L 0xfffc8fd003ffcf07f0bffc7)) (T.N (T.L 0xfc313f43ffcf37ffd2fc51bf) (T.L 0xfc507f0bffc857fffffc947f)))) (T.N (T.N (T.N (T.L 0x13ffc2fc603ffc707f33ffca) (T.L 0xfc603f23ffc207ffc5fc713f)) (T.N (T.L 0xfd61ff37ffc407ffc5fff4bf) (T.L 0xfc343f3bffcd2fffc0fc423f))) (T.N (T.N (T.L 0xfffc1fc403ffc717f2bffc8) (T.L 0xfc503f33ffcf0bffc6fc907f)) (T.N (T.L 0xfc23ff37ffcc2bffc0fc31ff) (T.L 0xfd103f37ffc60bffc3fc707f)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x3ffc5fc90fffca13f07ffcc) (T.L 0x7ffd0fc903ffca13f0bffc5)) (T.N (T.L 0xfcd03f3fffcb0fffc6fc507f) (T.L 0x13ffc9fc503ffc807f0bffc7))) (T.N (T.N (T.L 0xfc313f37ffcc07ffc7fc50bf) (T.L 0x13ffc6fc703ffc807f0bffc5)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))
def oMin39T : T := T.N (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x1)) (T.N (T.L 0x2) (T.L 0x3))) (T.N (T.N (T.L 0x4) (T.L 0x5)) (T.N (T.L 0x6) (T.L 0x7))))) (T.N (T.N (T.N (T.N (T.L 0x8) (T.L 0x9)) (T.N (T.L 0xa) (T.L 0xb))) (T.N (T.N (T.L 0xc) (T.L 0xd)) (T.N (T.L 0xc) (T.L 0xe)))) (T.N (T.N (T.N (T.L 0xf) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x14))) (T.N (T.N (T.L 0x12) (T.L 0x11)) (T.N (T.L 0x11) (T.L 0x10)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x16)) (T.N (T.L 0x11) (T.L 0x17))) (T.N (T.N (T.L 0x10) (T.L 0x18)) (T.N (T.L 0x19) (T.L 0x11)))) (T.N (T.N (T.N (T.L 0x1a) (T.L 0x1b)) (T.N (T.L 0x10) (T.L 0x18))) (T.N (T.N (T.L 0x10) (T.L 0x1d)) (T.N (T.L 0x1e) (T.L 0x1f))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x11)) (T.N (T.L 0x1b) (T.L 0x20))) (T.N (T.N (T.L 0x13) (T.L 0x10)) (T.N (T.L 0x15) (T.L 0x11)))) (T.N (T.N (T.N (T.L 0x11) (T.L 0x1c)) (T.N (T.L 0x18) (T.L 0x21))) (T.N (T.N (T.L 0x10) (T.L 0x22)) (T.N (T.L 0x10) (T.L 0x10))))))) (T.N (T.N (T.N (T.N (T.N (T.N (T.L 0x11) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x23)) (T.N (T.L 0x24) (T.L 0x10)))) (T.N (T.N (T.N (T.L 0x11) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x1c) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x1d))))) (T.N (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x11) (T.L 0x1a))) (T.N (T.N (T.L 0x1b) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x25)))) (T.N (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x26) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x10) (T.L 0x10)))))) (T.N (T.N (T.N (T.N (T.N (T.L 0x11) (T.L 0x11)) (T.N (T.L 0x10) (T.L 0x10))) (T.N (T.N (T.L 0x10) (T.L 0x10)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))))) (T.N (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))) (T.N (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0))) (T.N (T.N (T.L 0x0) (T.L 0x0)) (T.N (T.L 0x0) (T.L 0x0)))))))
def oParBits : Nat := 0x2b1136ef2329d6e2c462d32c02

def nfaCr (s : Nat) : Nat := nfaStateT.g 256 s &&& 15
def nfaP (s col : Nat) : Nat := (nfaStateT.g 256 s >>> (4 + 2 * col)) &&& 3

def nfaAccMask (s : Nat) : Nat :=
  let c1 := nfaStateT.g 256 s
  (if ((c1 >>> 4) &&& 3) == 1 then 1 else 0) |||
  (if ((c1 >>> 6) &&& 3) == 1 then 2 else 0) |||
  (if ((c1 >>> 8) &&& 3) == 1 then 4 else 0) |||
  (if ((c1 >>> 10) &&& 3) == 1 then 8 else 0)

def subCnt (subT : T) (sbit c : Nat) : Nat := subT.g sbit c &&& 255
def subElem (subT : T) (sbit c idx : Nat) : Nat := ((subT.g sbit c >>> 8) >>> (9 * idx)) &&& 511

def checkOneStep (s1 m s2 r2 : Nat) : Bool :=
  let c1 := nfaStateT.g 256 s1
  let r1 := canonRowsT.g 8 (c1 &&& 15)
  let a0 := r1 &&& 3; let a1 := (r1 >>> 2) &&& 3; let a2 := (r1 >>> 4) &&& 3; let a3 := (r1 >>> 6) &&& 3
  let b0 := r2 &&& 3; let b1 := (r2 >>> 2) &&& 3; let b2 := (r2 >>> 4) &&& 3; let b3 := (r2 >>> 6) &&& 3
  let x00 := if a0 == b0 then 1 else 0
  let x01 := if a0 == b1 then 1 else 0
  let x10 := if a1 == b0 then 1 else 0
  let x11 := if a1 == b1 then 1 else 0
  let x12 := if a1 == b2 then 1 else 0
  let x21 := if a2 == b1 then 1 else 0
  let x22 := if a2 == b2 then 1 else 0
  let x23 := if a2 == b3 then 1 else 0
  let x32 := if a3 == b2 then 1 else 0
  let x33 := if a3 == b3 then 1 else 0
  let m' :=
    (if ((c1 >>> 4) &&& 3) + x00 + x01 == 1 then 1 else 0) |||
    (if ((c1 >>> 6) &&& 3) + x10 + x11 + x12 == 1 then 2 else 0) |||
    (if ((c1 >>> 8) &&& 3) + x21 + x22 + x23 == 1 then 4 else 0) |||
    (if ((c1 >>> 10) &&& 3) + x32 + x33 == 1 then 8 else 0)
  if m' != m then false else
    let ri := r2InfoT.g 128 r2
    let p0 := cap2 (((ri >>> 4) &&& 3) + x00 + x10)
    let p1 := cap2 (((ri >>> 6) &&& 3) + x01 + x11 + x21)
    let p2 := cap2 (((ri >>> 8) &&& 3) + x12 + x22 + x32)
    let p3 := cap2 (((ri >>> 10) &&& 3) + x23 + x33)
    nfaStateT.g 256 s2 == ((ri &&& 15) ||| (p0 <<< 4) ||| (p1 <<< 6) ||| (p2 <<< 8) ||| (p3 <<< 10))

def checkWitLoop (cnt1 sub1 m sub2 wpack : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, s2sh, wsh =>
    let s2 := (sub2 >>> s2sh) &&& 511
    let w := (wpack >>> wsh) &&& 16383
    let j := w &&& 63
    if j < cnt1 then
      if checkOneStep ((sub1 >>> (9 * j)) &&& 511) m s2 (w >>> 6) then
        checkWitLoop cnt1 sub1 m sub2 wpack k (s2sh + 9) (wsh + 14)
      else false
    else false

def checkStateM (subT transT witT : T) (sbit tsh tmask wbit c : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    let raw1 := subT.g sbit c
    let c2 := (transT.g sbit c >>> (tsh * m)) &&& tmask
    let raw2 := subT.g sbit c2
    if checkWitLoop (raw1 &&& 255) (raw1 >>> 8) m (raw2 >>> 8) (witT.g wbit (c * 16 + m)) (raw2 &&& 255) 0 0 then
      checkStateM subT transT witT sbit tsh tmask wbit c m
    else false

def checkRange (subT transT witT : T) (sbit tsh tmask wbit lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if checkStateM subT transT witT sbit tsh tmask wbit (lo + k) 16 then
      checkRange subT transT witT sbit tsh tmask wbit lo k
    else false

lemma checkWitLoop_spec (cnt1 sub1 m sub2 wpack : Nat) :
    ∀ k s2sh wsh,
      checkWitLoop cnt1 sub1 m sub2 wpack k s2sh wsh = true →
      ∀ t < k,
        let s2 := (sub2 >>> (s2sh + 9 * t)) &&& 511
        let w := (wpack >>> (wsh + 14 * t)) &&& 16383
        let j := w &&& 63
        j < cnt1 ∧ w >>> 6 < 256 ∧ checkOneStep ((sub1 >>> (9 * j)) &&& 511) m s2 (w >>> 6) = true := by
  intro k
  induction k with
  | zero => intro _ _ _ t ht; omega
  | succ k ih =>
    intro s2sh wsh h t ht
    unfold checkWitLoop at h
    dsimp only at h
    split at h
    · rename_i hjlt
      split at h
      · rename_i hstep
        cases t with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          refine ⟨hjlt, ?_, hstep⟩
          have hw : (wpack >>> wsh &&& 16383) < 16384 := by
            have := Nat.and_le_right (n := wpack >>> wsh) (m := 16383); omega
          rw [Nat.shiftRight_eq_div_pow]; omega
        | succ t' =>
          have hrec := ih (s2sh + 9) (wsh + 14) h t' (by omega)
          have hs : s2sh + 9 + 9 * t' = s2sh + 9 * (t' + 1) := by omega
          have hw : wsh + 14 + 14 * t' = wsh + 14 * (t' + 1) := by omega
          simpa only [hs, hw] using hrec
      · exact Bool.noConfusion h
    · exact Bool.noConfusion h

lemma checkStateM_spec (subT transT witT : T) (sbit tsh tmask wbit c : Nat) :
    ∀ lim, checkStateM subT transT witT sbit tsh tmask wbit c lim = true →
      ∀ m < lim,
        let raw1 := subT.g sbit c
        let c2 := (transT.g sbit c >>> (tsh * m)) &&& tmask
        let raw2 := subT.g sbit c2
        checkWitLoop (raw1 &&& 255) (raw1 >>> 8) m (raw2 >>> 8) (witT.g wbit (c * 16 + m)) (raw2 &&& 255) 0 0 = true := by
  intro lim
  induction lim with
  | zero => intro _ m hm; omega
  | succ lim ih =>
    intro h m hm
    unfold checkStateM at h
    dsimp only at h
    split at h
    · rename_i hcur
      by_cases hml : m = lim
      · subst hml; exact hcur
      · exact ih h m (by omega)
    · exact Bool.noConfusion h

lemma checkRange_spec (subT transT witT : T) (sbit tsh tmask wbit lo : Nat) :
    ∀ k, checkRange subT transT witT sbit tsh tmask wbit lo k = true →
      ∀ t < k, checkStateM subT transT witT sbit tsh tmask wbit (lo + t) 16 = true := by
  intro k
  induction k with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro h t ht
    unfold checkRange at h
    split at h
    · rename_i hcur
      by_cases htk : t = k
      · subst htk; exact hcur
      · exact ih h t (by omega)
    · exact Bool.noConfusion h

lemma orMask_testBit (b0 b1 b2 b3 : Bool) (c : Fin 4) :
    ((if b0 then 1 else 0) ||| (if b1 then 2 else 0) |||
     (if b2 then 4 else 0) ||| (if b3 then 8 else 0)).testBit c.val =
    match c.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases c <;> decide

lemma packNfa_unpack_raw :
    natAll (fun cr =>
      natAll (fun p0 =>
        natAll (fun p1 =>
          natAll (fun p2 =>
            natAll (fun p3 =>
              let code := cr ||| (p0 <<< 4) ||| (p1 <<< 6) ||| (p2 <<< 8) ||| (p3 <<< 10)
              ((code &&& 15) == cr) &&
              (((code >>> 4) &&& 3) == p0) &&
              (((code >>> 6) &&& 3) == p1) &&
              (((code >>> 8) &&& 3) == p2) &&
              (((code >>> 10) &&& 3) == p3)) 3) 3) 3) 3) 15 = true := by
  decide +kernel

lemma packNfa_unpack (cr p0 p1 p2 p3 : Nat)
    (hcr : cr < 15) (h0 : p0 < 3) (h1 : p1 < 3) (h2 : p2 < 3) (h3 : p3 < 3) :
    let code := cr ||| (p0 <<< 4) ||| (p1 <<< 6) ||| (p2 <<< 8) ||| (p3 <<< 10)
    (code &&& 15) = cr ∧
    ((code >>> 4) &&& 3) = p0 ∧
    ((code >>> 6) &&& 3) = p1 ∧
    ((code >>> 8) &&& 3) = p2 ∧
    ((code >>> 10) &&& 3) = p3 := by
  have h := natAll_spec _ 3 (natAll_spec _ 3 (natAll_spec _ 3 (natAll_spec _ 3
    (natAll_spec _ 15 packNfa_unpack_raw cr hcr) p0 h0) p1 h1) p2 h2) p3 h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma cap2_lt_three (x : Nat) : cap2 x < 3 := by
  unfold cap2; split_ifs <;> omega

lemma checkOneStep_spec (s1 : Nat) (m : Fin 16) (s2 : Nat) (r2 : Fin 256)
    (h : checkOneStep s1 m.val s2 r2.val = true) :
    nfaCr s2 = r2InfoT.g 128 r2.val &&& 15 ∧
    (∀ c : Fin 4, (nfaP s1 c.val + degCrossNat (canonRowsT.g 8 (nfaCr s1)) r2.val c.val = 1) ↔
      maskBit m c = true) ∧
    (∀ c : Fin 4, nfaP s2 c.val =
      cap2 (degCrossNat r2.val (canonRowsT.g 8 (nfaCr s1)) c.val + degSameNat r2.val c.val)) := by
  unfold checkOneStep at h
  dsimp only at h
  set r1 := canonRowsT.g 8 (nfaStateT.g 256 s1 &&& 15)
  set x00 := if (r1 &&& 3) == (r2.val &&& 3) then 1 else 0
  set x01 := if (r1 &&& 3) == ((r2.val >>> 2) &&& 3) then 1 else 0
  set x10 := if ((r1 >>> 2) &&& 3) == (r2.val &&& 3) then 1 else 0
  set x11 := if ((r1 >>> 2) &&& 3) == ((r2.val >>> 2) &&& 3) then 1 else 0
  set x12 := if ((r1 >>> 2) &&& 3) == ((r2.val >>> 4) &&& 3) then 1 else 0
  set x21 := if ((r1 >>> 4) &&& 3) == ((r2.val >>> 2) &&& 3) then 1 else 0
  set x22 := if ((r1 >>> 4) &&& 3) == ((r2.val >>> 4) &&& 3) then 1 else 0
  set x23 := if ((r1 >>> 4) &&& 3) == ((r2.val >>> 6) &&& 3) then 1 else 0
  set x32 := if ((r1 >>> 6) &&& 3) == ((r2.val >>> 4) &&& 3) then 1 else 0
  set x33 := if ((r1 >>> 6) &&& 3) == ((r2.val >>> 6) &&& 3) then 1 else 0
  set m' :=
    (if ((nfaStateT.g 256 s1 >>> 4) &&& 3) + x00 + x01 == 1 then 1 else 0) |||
    (if ((nfaStateT.g 256 s1 >>> 6) &&& 3) + x10 + x11 + x12 == 1 then 2 else 0) |||
    (if ((nfaStateT.g 256 s1 >>> 8) &&& 3) + x21 + x22 + x23 == 1 then 4 else 0) |||
    (if ((nfaStateT.g 256 s1 >>> 10) &&& 3) + x32 + x33 == 1 then 8 else 0)
  have hmne : (m' != m.val) = false := by
    by_contra hne
    have htr : (m' != m.val) = true := by cases hc : (m' != m.val) <;> simp_all
    simp only [htr, ↓reduceIte] at h
    exact Bool.noConfusion h
  simp only [hmne, Bool.false_eq_true, ↓reduceIte] at h
  have hmeq : m' = m.val := by
    by_contra hne
    have : (m' != m.val) = true := bne_iff_ne.mpr hne
    rw [this] at hmne; exact Bool.noConfusion hmne
  have hs2eq := beq_iff_eq.mp h
  have hspec := canonPerm_spec r2
  have hcr2 : r2InfoT.g 128 r2.val &&& 15 < 15 := hspec.1
  set p0 := cap2 (((r2InfoT.g 128 r2.val >>> 4) &&& 3) + x00 + x10)
  set p1 := cap2 (((r2InfoT.g 128 r2.val >>> 6) &&& 3) + x01 + x11 + x21)
  set p2 := cap2 (((r2InfoT.g 128 r2.val >>> 8) &&& 3) + x12 + x22 + x32)
  set p3 := cap2 (((r2InfoT.g 128 r2.val >>> 10) &&& 3) + x23 + x33)
  have hunp := packNfa_unpack (r2InfoT.g 128 r2.val &&& 15) p0 p1 p2 p3 hcr2
    (cap2_lt_three _) (cap2_lt_three _) (cap2_lt_three _) (cap2_lt_three _)
  refine ⟨?_, ?_, ?_⟩
  · unfold nfaCr; rw [hs2eq]; exact hunp.1
  · intro c
    rw [maskBit_eq_testBit, ← hmeq]
    simp only [m', orMask_testBit]
    fin_cases c <;> simp only [nfaP, nfaCr, degCrossNat, beq_iff_eq,
      r1, x00, x01, x10, x11, x12, x21, x22, x23, x32, x33, add_assoc]
  · intro c
    have hds := hspec.2.2.2 c
    unfold nfaP
    rw [hs2eq]
    fin_cases c
    · change ((_ >>> 4) &&& 3) = _
      rw [hunp.2.1]; dsimp only [p0]
      have hds0 : degSameNat r2.val 0 = ((r2InfoT.g 128 r2.val) >>> 4) &&& 3 := hds
      change cap2 (((r2InfoT.g 128 r2.val >>> 4) &&& 3) + x00 + x10) =
        cap2 (degCrossNat r2.val (canonRowsT.g 8 (nfaCr s1)) 0 + degSameNat r2.val 0)
      rw [← hds0]; simp only [degCrossNat, nfaCr, r1, x00, x10, beq_iff_eq]
      congr 1; split_ifs <;> omega
    · change ((_ >>> 6) &&& 3) = _
      rw [hunp.2.2.1]; dsimp only [p1]
      have hds1 : degSameNat r2.val 1 = ((r2InfoT.g 128 r2.val) >>> 6) &&& 3 := hds
      change cap2 (((r2InfoT.g 128 r2.val >>> 6) &&& 3) + x01 + x11 + x21) =
        cap2 (degCrossNat r2.val (canonRowsT.g 8 (nfaCr s1)) 1 + degSameNat r2.val 1)
      rw [← hds1]; simp only [degCrossNat, nfaCr, r1, x01, x11, x21, beq_iff_eq]
      congr 1; split_ifs <;> omega
    · change ((_ >>> 8) &&& 3) = _
      rw [hunp.2.2.2.1]; dsimp only [p2]
      have hds2 : degSameNat r2.val 2 = ((r2InfoT.g 128 r2.val) >>> 8) &&& 3 := hds
      change cap2 (((r2InfoT.g 128 r2.val >>> 8) &&& 3) + x12 + x22 + x32) =
        cap2 (degCrossNat r2.val (canonRowsT.g 8 (nfaCr s1)) 2 + degSameNat r2.val 2)
      rw [← hds2]; simp only [degCrossNat, nfaCr, r1, x12, x22, x32, beq_iff_eq]
      congr 1; split_ifs <;> omega
    · change ((_ >>> 10) &&& 3) = _
      rw [hunp.2.2.2.2]; dsimp only [p3]
      have hds3 : degSameNat r2.val 3 = ((r2InfoT.g 128 r2.val) >>> 10) &&& 3 := hds
      change cap2 (((r2InfoT.g 128 r2.val >>> 10) &&& 3) + x23 + x33) =
        cap2 (degCrossNat r2.val (canonRowsT.g 8 (nfaCr s1)) 3 + degSameNat r2.val 3)
      rw [← hds3]; simp only [degCrossNat, nfaCr, r1, x23, x33, beq_iff_eq]
      congr 1; split_ifs <;> omega

/-! #### NFA Reachability and Sound Lifting Lemmas -/

def Reachable {k : ℕ} (M : Fin k → Fin 16) (s : Nat) : Prop :=
  ∃ (hcr : nfaCr s < 15) (rows : Fin (k + 1) → Fin 256),
    rows (Fin.last k) = canonRowFin ⟨nfaCr s, hcr⟩ ∧
    (∀ (i : Fin k) (c : Fin 4),
      ((if h : 0 < i.val then degCrossNat (rows i.castSucc).val (rows ⟨i.val - 1, by omega⟩).val c.val else 0) +
       degSameNat (rows i.castSucc).val c.val +
       degCrossNat (rows i.castSucc).val (rows ⟨i.val + 1, by omega⟩).val c.val = 1) ↔
      maskBit (M i) c = true) ∧
    (∀ c : Fin 4,
      cap2 ((if h : 0 < k then degCrossNat (rows (Fin.last k)).val (rows ⟨k - 1, by omega⟩).val c.val else 0) +
            degSameNat (rows (Fin.last k)).val c.val) = nfaP s c.val)

lemma reachable_start (s : Nat) (hcr : nfaCr s < 15)
    (hp : ∀ c : Fin 4, cap2 (degSameNat (canonRowsT.g 8 (nfaCr s)) c.val) = nfaP s c.val) :
    Reachable (k := 0) (fun i => Fin.elim0 i) s := by
  refine ⟨hcr, fun _ => canonRowFin ⟨nfaCr s, hcr⟩, rfl, fun i => Fin.elim0 i, fun c => ?_⟩
  simp only [lt_self_iff_false, ↓reduceDIte, zero_add, canonRowFin]
  exact hp c

lemma reachable_step {k : ℕ} {M : Fin k → Fin 16} {s1 s2 : Nat} {m : Fin 16} {r2 : Fin 256}
    (hR : Reachable M s1) (hstep : checkOneStep s1 m.val s2 r2.val = true) :
    Reachable (Fin.snoc M m) s2 := by
  rcases hR with ⟨hcr1, rows, hbot, hprev, hcap⟩
  have hst := checkOneStep_spec s1 m s2 r2 hstep
  have hspec := canonPerm_spec r2
  let p : Fin 256 := ⟨canonPermT.g 128 r2.val, canonPermT_lt r2⟩
  let cr2 : Fin 15 := ⟨r2InfoT.g 128 r2.val &&& 15, hspec.1⟩
  have hinj : Function.Injective (permFn p) := hspec.2.1
  have hcr2_eq : nfaCr s2 = cr2.val := hst.1
  have hcr2_lt : nfaCr s2 < 15 := by rw [hcr2_eq]; exact cr2.isLt
  let rows' : Fin (k + 2) → Fin 256 :=
    Fin.snoc (fun i : Fin (k + 1) => encodeRowColors (fun c => permFn p (rowCol (rows i) c)))
      (canonRowFin ⟨nfaCr s2, hcr2_lt⟩)
  have hrow'_prev : ∀ (i : Fin (k + 1)) (c : Fin 4),
      rowCol (rows' i.castSucc) c = permFn p (rowCol (rows i) c) := by
    intro i c
    simp only [rows', Fin.snoc_castSucc]
    exact rowCol_encodeRowColors _ c
  have hrow'_last : ∀ c : Fin 4,
      rowCol (rows' (Fin.last (k + 1))) c = permFn p (rowCol r2 c) := by
    intro c
    simp only [rows', Fin.snoc_last, canonRowFin, rowCol]
    apply Fin.ext
    change ((canonRowsT.g 8 (nfaCr s2)) >>> (2 * c.val)) &&& 3 = (permFn p (rowCol r2 c)).val
    rw [hcr2_eq]
    exact (hspec.2.2.1 c).symm
  have hsame_prev : ∀ (i : Fin (k + 1)) (c : Fin 4),
      degSameNat (rows' i.castSucc).val c.val = degSameNat (rows i).val c.val :=
    fun i c => perm_preserves_degSame (permFn p) hinj (rows i) (rows' i.castSucc) (hrow'_prev i) c
  have hcross_prev : ∀ (i j : Fin (k + 1)) (c : Fin 4),
      degCrossNat (rows' i.castSucc).val (rows' j.castSucc).val c.val =
      degCrossNat (rows i).val (rows j).val c.val :=
    fun i j c => perm_preserves_degCross (permFn p) hinj (rows i) (rows j)
      (rows' i.castSucc) (rows' j.castSucc) (hrow'_prev i) (hrow'_prev j) c
  refine ⟨hcr2_lt, rows', ?_, ?_, ?_⟩
  · simp [rows']
  · intro i c
    by_cases hik : i.val < k
    · let i0 : Fin k := ⟨i.val, hik⟩
      have hi_eq : i = i0.castSucc := Fin.ext rfl
      have hsnoc : (Fin.snoc M m : Fin (k + 1) → Fin 16) i = M i0 := by
        simp only [hi_eq, Fin.snoc_castSucc]
      rw [hsnoc]
      have hc1 : (rows' i.castSucc) = rows' (i0.castSucc).castSucc := by congr 1
      have hc2 : (rows' ⟨i.val + 1, by omega⟩) = rows' (⟨i0.val + 1, by omega⟩ : Fin (k + 1)).castSucc := by
        congr 1
      rw [hc1, hc2, hsame_prev i0.castSucc c, hcross_prev i0.castSucc ⟨i0.val + 1, by omega⟩ c]
      have hpr : (if h : 0 < i.val then degCrossNat (rows' i0.castSucc.castSucc).val (rows' ⟨i.val - 1, by omega⟩).val c.val else 0) =
          (if h : 0 < i0.val then degCrossNat (rows i0.castSucc).val (rows ⟨i0.val - 1, by omega⟩).val c.val else 0) := by
        by_cases h0 : 0 < i0.val
        · have h0' : 0 < i.val := h0
          simp only [h0, h0', ↓reduceDIte]
          have hc0 : (rows' ⟨i.val - 1, by omega⟩) = rows' (⟨i0.val - 1, by omega⟩ : Fin (k + 1)).castSucc := by congr 1
          rw [hc0, hcross_prev i0.castSucc ⟨i0.val - 1, by omega⟩ c]
        · have h0' : ¬ (0 < i.val) := h0
          simp only [h0, h0', ↓reduceDIte]
      rw [hpr]
      exact hprev i0 c
    · have hik_eq : i = Fin.last k := Fin.ext (by simp; omega)
      subst hik_eq
      rw [Fin.snoc_last]
      have hl2 : (⟨(Fin.last k).val + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
      rw [hl2, hsame_prev (Fin.last k) c]
      have hcr_bot : degCrossNat (rows' (Fin.last k).castSucc).val (rows' (Fin.last (k + 1))).val c.val =
          degCrossNat (canonRowsT.g 8 (nfaCr s1)) r2.val c.val := by
        have h := perm_preserves_degCross (permFn p) hinj (rows (Fin.last k)) r2
          (rows' (Fin.last k).castSucc) (rows' (Fin.last (k + 1))) (hrow'_prev (Fin.last k)) hrow'_last c
        rw [h, hbot]; rfl
      have hpr : (if h : 0 < (Fin.last k).val then degCrossNat (rows' (Fin.last k).castSucc).val (rows' ⟨(Fin.last k).val - 1, by omega⟩).val c.val else 0) =
          (if h : 0 < k then degCrossNat (rows (Fin.last k)).val (rows ⟨k - 1, by omega⟩).val c.val else 0) := by
        by_cases h0 : 0 < k
        · simp only [Fin.val_last, h0, ↓reduceDIte]
          have hc0 : (rows' ⟨k - 1, by omega⟩) = rows' (⟨k - 1, by omega⟩ : Fin (k + 1)).castSucc := rfl
          rw [hc0, hcross_prev (Fin.last k) ⟨k - 1, by omega⟩ c]
        · simp only [Fin.val_last, h0, ↓reduceDIte]
      rw [hpr, hcr_bot, ← cap2_add_eq_one, hcap c]
      exact hst.2.1 c
  · intro c
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    have hprevk : (⟨k + 1 - 1, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext (by simp)
    rw [hprevk]
    have hcr := perm_preserves_degCross (permFn p) hinj r2 (rows (Fin.last k))
      (rows' (Fin.last (k + 1))) (rows' (Fin.last k).castSucc) hrow'_last (hrow'_prev (Fin.last k)) c
    have hsm := perm_preserves_degSame (permFn p) hinj r2 (rows' (Fin.last (k + 1))) hrow'_last c
    rw [hcr, hsm, hbot]
    exact (hst.2.2 c).symm

lemma realizable_of_reachable_acc {k : ℕ} {M : Fin k → Fin 16} {s : Nat} {m : Fin 16}
    (hR : Reachable M s) (hacc : nfaAccMask s = m.val) :
    Realizable (Fin.snoc M m) := by
  rcases hR with ⟨hcr, rows, _, hprev, hcap⟩
  refine ⟨fun p => rowCol (rows p.1) p.2, ?_⟩
  funext ⟨i, c⟩
  rw [eq_iff_iff, eqOneMap_iff_filter_card]
  have hdec := nbr_card_decomp rows i c
  let M' : Fin (k + 1) → Fin 16 := Fin.snoc M m
  change (Finset.univ.filter (fun q : Fin (k + 1) × Fin 4 =>
    IsNbr (i, c) q ∧ rowCol (rows q.1) q.2 = rowCol (rows i) c)).card = 1 ↔
    maskBit (M' i) c = true
  rw [hdec]
  by_cases hik : i.val < k
  · let i0 : Fin k := ⟨i.val, hik⟩
    have hi_eq : i = i0.castSucc := Fin.ext rfl
    have hM' : M' i = M i0 := by simp only [M', hi_eq, Fin.snoc_castSucc]
    rw [hM', hi_eq]
    have hlt : i0.castSucc.val + 1 < k + 1 := by simp [i0]; omega
    simp only [hlt, ↓reduceDIte]
    exact hprev i0 c
  · have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
    have hM' : M' i = m := by simp only [M', hi_eq, Fin.snoc_last]
    rw [hM', hi_eq]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    have hcap1 : (cap2 ((if h : 0 < k then degCrossNat (rows (Fin.last k)).val (rows ⟨k - 1, by omega⟩).val c.val else 0) +
        degSameNat (rows (Fin.last k)).val c.val) = 1) ↔
        ((if h : 0 < k then degCrossNat (rows (Fin.last k)).val (rows ⟨k - 1, by omega⟩).val c.val else 0) +
         degSameNat (rows (Fin.last k)).val c.val = 1) := by
      simpa using cap2_add_eq_one _ 0
    rw [← hcap1, hcap c, maskBit_eq_testBit, ← hacc, nfaAccMask, orMask_testBit]
    fin_cases c <;> simp [nfaP]

/-! #### Verification of L_even (12 states) and L_odd (102 states) Certificates -/

def startSubOk (subT : T) (sbit : Nat) : Bool :=
  let raw := subT.g sbit 0
  let cnt := raw &&& 255
  let sub := raw >>> 8
  natAll (fun idx =>
    let s := (sub >>> (9 * idx)) &&& 511
    let c := nfaStateT.g 256 s
    let cr := c &&& 15
    decide (cr < 15) &&
    let r := canonRowsT.g 8 cr
    natAll (fun col => cap2 (degSameNat r col) == ((c >>> (4 + 2 * col)) &&& 3)) 4) cnt

lemma startSubOk_spec (subT : T) (sbit : Nat) (h : startSubOk subT sbit = true) :
    ∀ idx < subCnt subT sbit 0, Reachable (k := 0) (fun i => Fin.elim0 i) (subElem subT sbit 0 idx) := by
  intro idx hidx
  have hi := natAll_spec _ _ h idx hidx
  simp only [Bool.and_eq_true] at hi
  apply reachable_start _ (of_decide_eq_true hi.1)
  intro c
  have hc := natAll_spec _ 4 hi.2 c.val c.isLt
  exact beq_iff_eq.mp hc

lemma e_start_ok : startSubOk eSubT 8 = true := by decide +kernel
lemma o_start_ok : startSubOk oSubT 64 = true := by decide +kernel

def eTransFn (c m : Nat) : Nat := (eTransT.g 8 c >>> (4 * m)) &&& 15
def eAccFn (c m : Nat) : Nat := (eAccT.g 8 c >>> (6 * m)) &&& 63
def oTransFn (c m : Nat) : Nat := (oTransT.g 64 c >>> (7 * m)) &&& 127
def oAccFn (c m : Nat) : Nat := (oAccT.g 64 c >>> (6 * m)) &&& 63

lemma e_trans_lt_raw :
    natAll (fun c => natAll (fun m => decide (eTransFn c m < 12)) 16) 12 = true := by decide +kernel

lemma e_par_0 : eParBits.testBit 0 = false := by decide +kernel

lemma e_par_step_raw :
    natAll (fun c => natAll (fun m =>
      eParBits.testBit (eTransFn c m) == xor (eParBits.testBit c) ((rowPopNat m % 2) == 1)) 16) 12 = true := by
  decide +kernel

lemma e_acc_ok_raw :
    natAll (fun c => natAll (fun m =>
      if xor (eParBits.testBit c) ((rowPopNat m % 2) == 1) == false then
        let j := eAccFn c m
        decide (j < subCnt eSubT 8 c) && (nfaAccMask (subElem eSubT 8 c j) == m)
      else true) 16) 12 = true := by
  decide +kernel

lemma t_even : checkRange eSubT eTransT eWitT 8 4 15 128 0 12 = true := by decide +kernel

lemma o_trans_lt_raw :
    natAll (fun c => natAll (fun m => decide (oTransFn c m < 102)) 16) 102 = true := by decide +kernel

lemma o_min39_0 : oMin39T.g 64 0 = 0 := by decide +kernel

lemma o_min39_step_raw :
    natAll (fun c => decide (oMin39T.g 64 c < 39) &&
      natAll (fun m =>
        oMin39T.g 64 (oTransFn c m) == minTransT.g 512 (oMin39T.g 64 c * 16 + m)) 16) 102 = true := by
  decide +kernel

lemma o_par_0 : oParBits.testBit 0 = false := by decide +kernel

lemma o_par_step_raw :
    natAll (fun c => natAll (fun m =>
      oParBits.testBit (oTransFn c m) == xor (oParBits.testBit c) ((rowPopNat m % 2) == 1)) 16) 102 = true := by
  decide +kernel

lemma o_acc_ok_raw :
    natAll (fun c => natAll (fun m =>
      if xor (oParBits.testBit c) ((rowPopNat m % 2) == 1) &&
         minAccBits.testBit (minTransT.g 512 (oMin39T.g 64 c * 16 + m)) then
        let j := oAccFn c m
        decide (j < subCnt oSubT 64 c) && (nfaAccMask (subElem oSubT 64 c j) == m)
      else true) 16) 102 = true := by
  decide +kernel

lemma t_odd_0 : checkRange oSubT oTransT oWitT 64 7 127 1024 0 3 = true := by decide +kernel
lemma t_odd_3 : checkRange oSubT oTransT oWitT 64 7 127 1024 3 3 = true := by decide +kernel
lemma t_odd_6 : checkRange oSubT oTransT oWitT 64 7 127 1024 6 3 = true := by decide +kernel
lemma t_odd_9 : checkRange oSubT oTransT oWitT 64 7 127 1024 9 3 = true := by decide +kernel
lemma t_odd_12 : checkRange oSubT oTransT oWitT 64 7 127 1024 12 3 = true := by decide +kernel
lemma t_odd_15 : checkRange oSubT oTransT oWitT 64 7 127 1024 15 3 = true := by decide +kernel
lemma t_odd_18 : checkRange oSubT oTransT oWitT 64 7 127 1024 18 3 = true := by decide +kernel
lemma t_odd_21 : checkRange oSubT oTransT oWitT 64 7 127 1024 21 3 = true := by decide +kernel
lemma t_odd_24 : checkRange oSubT oTransT oWitT 64 7 127 1024 24 3 = true := by decide +kernel
lemma t_odd_27 : checkRange oSubT oTransT oWitT 64 7 127 1024 27 3 = true := by decide +kernel
lemma t_odd_30 : checkRange oSubT oTransT oWitT 64 7 127 1024 30 3 = true := by decide +kernel
lemma t_odd_33 : checkRange oSubT oTransT oWitT 64 7 127 1024 33 3 = true := by decide +kernel
lemma t_odd_36 : checkRange oSubT oTransT oWitT 64 7 127 1024 36 3 = true := by decide +kernel
lemma t_odd_39 : checkRange oSubT oTransT oWitT 64 7 127 1024 39 3 = true := by decide +kernel
lemma t_odd_42 : checkRange oSubT oTransT oWitT 64 7 127 1024 42 3 = true := by decide +kernel
lemma t_odd_45 : checkRange oSubT oTransT oWitT 64 7 127 1024 45 3 = true := by decide +kernel
lemma t_odd_48 : checkRange oSubT oTransT oWitT 64 7 127 1024 48 3 = true := by decide +kernel
lemma t_odd_51 : checkRange oSubT oTransT oWitT 64 7 127 1024 51 3 = true := by decide +kernel
lemma t_odd_54 : checkRange oSubT oTransT oWitT 64 7 127 1024 54 3 = true := by decide +kernel
lemma t_odd_57 : checkRange oSubT oTransT oWitT 64 7 127 1024 57 3 = true := by decide +kernel
lemma t_odd_60 : checkRange oSubT oTransT oWitT 64 7 127 1024 60 3 = true := by decide +kernel
lemma t_odd_63 : checkRange oSubT oTransT oWitT 64 7 127 1024 63 3 = true := by decide +kernel
lemma t_odd_66 : checkRange oSubT oTransT oWitT 64 7 127 1024 66 3 = true := by decide +kernel
lemma t_odd_69 : checkRange oSubT oTransT oWitT 64 7 127 1024 69 3 = true := by decide +kernel
lemma t_odd_72 : checkRange oSubT oTransT oWitT 64 7 127 1024 72 3 = true := by decide +kernel
lemma t_odd_75 : checkRange oSubT oTransT oWitT 64 7 127 1024 75 3 = true := by decide +kernel
lemma t_odd_78 : checkRange oSubT oTransT oWitT 64 7 127 1024 78 3 = true := by decide +kernel
lemma t_odd_81 : checkRange oSubT oTransT oWitT 64 7 127 1024 81 3 = true := by decide +kernel
lemma t_odd_84 : checkRange oSubT oTransT oWitT 64 7 127 1024 84 3 = true := by decide +kernel
lemma t_odd_87 : checkRange oSubT oTransT oWitT 64 7 127 1024 87 3 = true := by decide +kernel
lemma t_odd_90 : checkRange oSubT oTransT oWitT 64 7 127 1024 90 3 = true := by decide +kernel
lemma t_odd_93 : checkRange oSubT oTransT oWitT 64 7 127 1024 93 3 = true := by decide +kernel
lemma t_odd_96 : checkRange oSubT oTransT oWitT 64 7 127 1024 96 3 = true := by decide +kernel
lemma t_odd_99 : checkRange oSubT oTransT oWitT 64 7 127 1024 99 3 = true := by decide +kernel

lemma o_wit_all (c : Nat) (hc : c < 102) : checkStateM oSubT oTransT oWitT 64 7 127 1024 c 16 = true := by
  by_cases h0 : c < 3
  · have h := checkRange_spec _ _ _ _ _ _ _ 0 3 t_odd_0 (c - 0) (by omega)
    rwa [show 0 + (c - 0) = c by omega] at h
  by_cases h3 : c < 6
  · have h := checkRange_spec _ _ _ _ _ _ _ 3 3 t_odd_3 (c - 3) (by omega)
    rwa [show 3 + (c - 3) = c by omega] at h
  by_cases h6 : c < 9
  · have h := checkRange_spec _ _ _ _ _ _ _ 6 3 t_odd_6 (c - 6) (by omega)
    rwa [show 6 + (c - 6) = c by omega] at h
  by_cases h9 : c < 12
  · have h := checkRange_spec _ _ _ _ _ _ _ 9 3 t_odd_9 (c - 9) (by omega)
    rwa [show 9 + (c - 9) = c by omega] at h
  by_cases h12 : c < 15
  · have h := checkRange_spec _ _ _ _ _ _ _ 12 3 t_odd_12 (c - 12) (by omega)
    rwa [show 12 + (c - 12) = c by omega] at h
  by_cases h15 : c < 18
  · have h := checkRange_spec _ _ _ _ _ _ _ 15 3 t_odd_15 (c - 15) (by omega)
    rwa [show 15 + (c - 15) = c by omega] at h
  by_cases h18 : c < 21
  · have h := checkRange_spec _ _ _ _ _ _ _ 18 3 t_odd_18 (c - 18) (by omega)
    rwa [show 18 + (c - 18) = c by omega] at h
  by_cases h21 : c < 24
  · have h := checkRange_spec _ _ _ _ _ _ _ 21 3 t_odd_21 (c - 21) (by omega)
    rwa [show 21 + (c - 21) = c by omega] at h
  by_cases h24 : c < 27
  · have h := checkRange_spec _ _ _ _ _ _ _ 24 3 t_odd_24 (c - 24) (by omega)
    rwa [show 24 + (c - 24) = c by omega] at h
  by_cases h27 : c < 30
  · have h := checkRange_spec _ _ _ _ _ _ _ 27 3 t_odd_27 (c - 27) (by omega)
    rwa [show 27 + (c - 27) = c by omega] at h
  by_cases h30 : c < 33
  · have h := checkRange_spec _ _ _ _ _ _ _ 30 3 t_odd_30 (c - 30) (by omega)
    rwa [show 30 + (c - 30) = c by omega] at h
  by_cases h33 : c < 36
  · have h := checkRange_spec _ _ _ _ _ _ _ 33 3 t_odd_33 (c - 33) (by omega)
    rwa [show 33 + (c - 33) = c by omega] at h
  by_cases h36 : c < 39
  · have h := checkRange_spec _ _ _ _ _ _ _ 36 3 t_odd_36 (c - 36) (by omega)
    rwa [show 36 + (c - 36) = c by omega] at h
  by_cases h39 : c < 42
  · have h := checkRange_spec _ _ _ _ _ _ _ 39 3 t_odd_39 (c - 39) (by omega)
    rwa [show 39 + (c - 39) = c by omega] at h
  by_cases h42 : c < 45
  · have h := checkRange_spec _ _ _ _ _ _ _ 42 3 t_odd_42 (c - 42) (by omega)
    rwa [show 42 + (c - 42) = c by omega] at h
  by_cases h45 : c < 48
  · have h := checkRange_spec _ _ _ _ _ _ _ 45 3 t_odd_45 (c - 45) (by omega)
    rwa [show 45 + (c - 45) = c by omega] at h
  by_cases h48 : c < 51
  · have h := checkRange_spec _ _ _ _ _ _ _ 48 3 t_odd_48 (c - 48) (by omega)
    rwa [show 48 + (c - 48) = c by omega] at h
  by_cases h51 : c < 54
  · have h := checkRange_spec _ _ _ _ _ _ _ 51 3 t_odd_51 (c - 51) (by omega)
    rwa [show 51 + (c - 51) = c by omega] at h
  by_cases h54 : c < 57
  · have h := checkRange_spec _ _ _ _ _ _ _ 54 3 t_odd_54 (c - 54) (by omega)
    rwa [show 54 + (c - 54) = c by omega] at h
  by_cases h57 : c < 60
  · have h := checkRange_spec _ _ _ _ _ _ _ 57 3 t_odd_57 (c - 57) (by omega)
    rwa [show 57 + (c - 57) = c by omega] at h
  by_cases h60 : c < 63
  · have h := checkRange_spec _ _ _ _ _ _ _ 60 3 t_odd_60 (c - 60) (by omega)
    rwa [show 60 + (c - 60) = c by omega] at h
  by_cases h63 : c < 66
  · have h := checkRange_spec _ _ _ _ _ _ _ 63 3 t_odd_63 (c - 63) (by omega)
    rwa [show 63 + (c - 63) = c by omega] at h
  by_cases h66 : c < 69
  · have h := checkRange_spec _ _ _ _ _ _ _ 66 3 t_odd_66 (c - 66) (by omega)
    rwa [show 66 + (c - 66) = c by omega] at h
  by_cases h69 : c < 72
  · have h := checkRange_spec _ _ _ _ _ _ _ 69 3 t_odd_69 (c - 69) (by omega)
    rwa [show 69 + (c - 69) = c by omega] at h
  by_cases h72 : c < 75
  · have h := checkRange_spec _ _ _ _ _ _ _ 72 3 t_odd_72 (c - 72) (by omega)
    rwa [show 72 + (c - 72) = c by omega] at h
  by_cases h75 : c < 78
  · have h := checkRange_spec _ _ _ _ _ _ _ 75 3 t_odd_75 (c - 75) (by omega)
    rwa [show 75 + (c - 75) = c by omega] at h
  by_cases h78 : c < 81
  · have h := checkRange_spec _ _ _ _ _ _ _ 78 3 t_odd_78 (c - 78) (by omega)
    rwa [show 78 + (c - 78) = c by omega] at h
  by_cases h81 : c < 84
  · have h := checkRange_spec _ _ _ _ _ _ _ 81 3 t_odd_81 (c - 81) (by omega)
    rwa [show 81 + (c - 81) = c by omega] at h
  by_cases h84 : c < 87
  · have h := checkRange_spec _ _ _ _ _ _ _ 84 3 t_odd_84 (c - 84) (by omega)
    rwa [show 84 + (c - 84) = c by omega] at h
  by_cases h87 : c < 90
  · have h := checkRange_spec _ _ _ _ _ _ _ 87 3 t_odd_87 (c - 87) (by omega)
    rwa [show 87 + (c - 87) = c by omega] at h
  by_cases h90 : c < 93
  · have h := checkRange_spec _ _ _ _ _ _ _ 90 3 t_odd_90 (c - 90) (by omega)
    rwa [show 90 + (c - 90) = c by omega] at h
  by_cases h93 : c < 96
  · have h := checkRange_spec _ _ _ _ _ _ _ 93 3 t_odd_93 (c - 93) (by omega)
    rwa [show 93 + (c - 93) = c by omega] at h
  by_cases h96 : c < 99
  · have h := checkRange_spec _ _ _ _ _ _ _ 96 3 t_odd_96 (c - 96) (by omega)
    rwa [show 96 + (c - 96) = c by omega] at h
  have h := checkRange_spec _ _ _ _ _ _ _ 99 3 t_odd_99 (c - 99) (by omega)
  rwa [show 99 + (c - 99) = c by omega] at h

/-! #### Inductive Soundness of L_even and L_odd -> Complete Lower Bound -/

def eRun : (k : ℕ) → (Fin k → Fin 16) → Nat
  | 0, _ => 0
  | k + 1, M => eTransFn (eRun k (fun i => M i.castSucc)) (M (Fin.last k)).val

lemma eRun_sound (k : ℕ) (M : Fin k → Fin 16) :
    eRun k M < 12 ∧
    eParBits.testBit (eRun k M) = ((∑ i : Fin k, rowPop (M i)) % 2 == 1) ∧
    (∀ idx < subCnt eSubT 8 (eRun k M), Reachable M (subElem eSubT 8 (eRun k M) idx)) := by
  induction k with
  | zero =>
    refine ⟨by simp [eRun], ?_, ?_⟩
    · simp only [eRun, Finset.univ_eq_empty, Finset.sum_empty]; exact e_par_0
    · intro idx hidx
      have hM : M = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hM]; exact startSubOk_spec eSubT 8 e_start_ok idx hidx
  | succ k ih =>
    let M0 : Fin k → Fin 16 := fun i => M i.castSucc
    let m : Fin 16 := M (Fin.last k)
    have ⟨hlt, hpar, hreach⟩ := ih M0
    have hlt2 : eTransFn (eRun k M0) m.val < 12 :=
      of_decide_eq_true (natAll_spec _ 16 (natAll_spec _ 12 e_trans_lt_raw (eRun k M0) hlt) m.val m.isLt)
    have hpar2 : eParBits.testBit (eTransFn (eRun k M0) m.val) =
        ((∑ i : Fin (k + 1), rowPop (M i)) % 2 == 1) := by
      have hp := natAll_spec _ 16 (natAll_spec _ 12 e_par_step_raw (eRun k M0) hlt) m.val m.isLt
      rw [beq_iff_eq.mp hp, hpar, Fin.sum_univ_castSucc, ← rowPop_eq_nat m]
      have hxor : ∀ a b : ℕ, xor ((a % 2) == 1) ((b % 2) == 1) = (((a + b) % 2) == 1) := by
        intro a b
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [Nat.add_mod, ha, hb]
      exact hxor _ _
    have hsnoc : Fin.snoc M0 m = M := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp [m]
      · intro j; simp [M0]
    refine ⟨hlt2, hpar2, ?_⟩
    intro idx hidx
    have hsm := checkRange_spec _ _ _ _ _ _ _ 0 12 t_even (eRun k M0) hlt
    simp only [Nat.zero_add] at hsm
    have hw := checkStateM_spec _ _ _ _ _ _ _ (eRun k M0) 16 hsm m.val m.isLt
    have hloop := checkWitLoop_spec _ _ _ _ _ _ 0 0 hw idx hidx
    simp only [Nat.zero_add] at hloop
    rcases hloop with ⟨hjlt, hr2lt, hstep⟩
    have hR1 := hreach _ hjlt
    have hR2 := reachable_step hR1 (r2 := ⟨_, hr2lt⟩) hstep
    rwa [hsnoc] at hR2

lemma lower_bound_even {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin 16)
    (heven : ((∑ i : Fin n, rowPop (M i)) % 2 == 1) = false) : Realizable M := by
  cases n with
  | zero => omega
  | succ k =>
    let M0 : Fin k → Fin 16 := fun i => M i.castSucc
    let m : Fin 16 := M (Fin.last k)
    have ⟨hlt, hpar, hreach⟩ := eRun_sound k M0
    have hxor : xor (eParBits.testBit (eRun k M0)) ((rowPopNat m.val % 2) == 1) = false := by
      rw [hpar, ← rowPop_eq_nat m]
      have hsum : (∑ i : Fin (k + 1), rowPop (M i)) = (∑ i : Fin k, rowPop (M0 i)) + rowPop m :=
        Fin.sum_univ_castSucc (fun i => rowPop (M i))
      rw [hsum] at heven
      rcases Nat.mod_two_eq_zero_or_one (∑ i : Fin k, rowPop (M0 i)) with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one (rowPop m) with hb | hb <;>
        simp [Nat.add_mod, ha, hb] at heven ⊢
    have ha := natAll_spec _ 16 (natAll_spec _ 12 e_acc_ok_raw (eRun k M0) hlt) m.val m.isLt
    simp only [hxor, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ha
    have hsnoc : Fin.snoc M0 m = M := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp [m]
      · intro j; simp [M0]
    rw [← hsnoc]
    exact realizable_of_reachable_acc (hreach _ (of_decide_eq_true ha.1)) ha.2

def oRun : (k : ℕ) → (Fin k → Fin 16) → Nat
  | 0, _ => 0
  | k + 1, M => oTransFn (oRun k (fun i => M i.castSucc)) (M (Fin.last k)).val

lemma oRun_sound (k : ℕ) (M : Fin k → Fin 16) :
    oRun k M < 102 ∧
    oMin39T.g 64 (oRun k M) = (dfaRunAux k M).val ∧
    oParBits.testBit (oRun k M) = ((∑ i : Fin k, rowPop (M i)) % 2 == 1) ∧
    (∀ idx < subCnt oSubT 64 (oRun k M), Reachable M (subElem oSubT 64 (oRun k M) idx)) := by
  induction k with
  | zero =>
    refine ⟨by simp [oRun], ?_, ?_, ?_⟩
    · simp only [oRun, dfaRunAux, Fin.val_zero]; exact o_min39_0
    · simp only [oRun, Finset.univ_eq_empty, Finset.sum_empty]; exact o_par_0
    · intro idx hidx
      have hM : M = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hM]; exact startSubOk_spec oSubT 64 o_start_ok idx hidx
  | succ k ih =>
    let M0 : Fin k → Fin 16 := fun i => M i.castSucc
    let m : Fin 16 := M (Fin.last k)
    have ⟨hlt, hmin, hpar, hreach⟩ := ih M0
    have hlt2 : oTransFn (oRun k M0) m.val < 102 :=
      of_decide_eq_true (natAll_spec _ 16 (natAll_spec _ 102 o_trans_lt_raw (oRun k M0) hlt) m.val m.isLt)
    have hmin2 : oMin39T.g 64 (oTransFn (oRun k M0) m.val) = (dfaRunAux (k + 1) M).val := by
      have hm1 := natAll_spec _ 102 o_min39_step_raw (oRun k M0) hlt
      have hm2 := natAll_spec _ 16 ((Bool.and_eq_true _ _).mp hm1).2 m.val m.isLt
      rw [beq_iff_eq.mp hm2, hmin]
      rfl
    have hpar2 : oParBits.testBit (oTransFn (oRun k M0) m.val) =
        ((∑ i : Fin (k + 1), rowPop (M i)) % 2 == 1) := by
      have hp := natAll_spec _ 16 (natAll_spec _ 102 o_par_step_raw (oRun k M0) hlt) m.val m.isLt
      rw [beq_iff_eq.mp hp, hpar, Fin.sum_univ_castSucc, ← rowPop_eq_nat m]
      have hxor : ∀ a b : ℕ, xor ((a % 2) == 1) ((b % 2) == 1) = (((a + b) % 2) == 1) := by
        intro a b
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [Nat.add_mod, ha, hb]
      exact hxor _ _
    have hsnoc : Fin.snoc M0 m = M := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp [m]
      · intro j; simp [M0]
    refine ⟨hlt2, hmin2, hpar2, ?_⟩
    intro idx hidx
    have hsm := o_wit_all (oRun k M0) hlt
    have hw := checkStateM_spec _ _ _ _ _ _ _ (oRun k M0) 16 hsm m.val m.isLt
    have hloop := checkWitLoop_spec _ _ _ _ _ _ 0 0 hw idx hidx
    simp only [Nat.zero_add] at hloop
    rcases hloop with ⟨hjlt, hr2lt, hstep⟩
    have hR1 := hreach _ hjlt
    have hR2 := reachable_step hR1 (r2 := ⟨_, hr2lt⟩) hstep
    rwa [hsnoc] at hR2

lemma lower_bound_odd {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin 16)
    (hodd : ((∑ i : Fin n, rowPop (M i)) % 2 == 1) = true) (hacc : dfaAccepts M) : Realizable M := by
  cases n with
  | zero => omega
  | succ k =>
    let M0 : Fin k → Fin 16 := fun i => M i.castSucc
    let m : Fin 16 := M (Fin.last k)
    have ⟨hlt, hmin, hpar, hreach⟩ := oRun_sound k M0
    have hxor : xor (oParBits.testBit (oRun k M0)) ((rowPopNat m.val % 2) == 1) = true := by
      rw [hpar, ← rowPop_eq_nat m]
      have hsum : (∑ i : Fin (k + 1), rowPop (M i)) = (∑ i : Fin k, rowPop (M0 i)) + rowPop m :=
        Fin.sum_univ_castSucc (fun i => rowPop (M i))
      rw [hsum] at hodd
      rcases Nat.mod_two_eq_zero_or_one (∑ i : Fin k, rowPop (M0 i)) with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one (rowPop m) with hb | hb <;>
        simp [Nat.add_mod, ha, hb] at hodd ⊢
    have hacc' : minAccBits.testBit (minTransT.g 512 (oMin39T.g 64 (oRun k M0) * 16 + m.val)) = true := by
      rw [hmin]; exact hacc
    have ha := natAll_spec _ 16 (natAll_spec _ 102 o_acc_ok_raw (oRun k M0) hlt) m.val m.isLt
    simp only [hxor, hacc', Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ha
    have hsnoc : Fin.snoc M0 m = M := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp [m]
      · intro j; simp [M0]
    rw [← hsnoc]
    exact realizable_of_reachable_acc (hreach _ (of_decide_eq_true ha.1)) ha.2

theorem lower_bound {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin 16) (hacc : dfaAccepts M) :
    Realizable M := by
  cases hp : ((∑ i : Fin n, rowPop (M i)) % 2 == 1)
  · exact lower_bound_even hn M hp
  · exact lower_bound_odd hn M hp hacc

/-! ### Part 5: Final Assembly -> Exact Equality a n = dfaCount n and Main Theorem -/

theorem a_eq_dfaCount (n : ℕ) (hn : 1 ≤ n) : a n = dfaCount n := by
  rw [a_eq_card_realizable, dfaCount]
  congr 1
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨upper_bound hn M, lower_bound hn M⟩

end A221589Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a221589.main :=
  A221589Proof.main_of_a_eq_dfaCount A221589Proof.a_eq_dfaCount
