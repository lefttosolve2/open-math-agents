import Mathlib

/-!
# Exact counts of equal-energy motifs

Source: https://mathoverflow.net/questions/317024
Credit: @marcusbuffett

A motif is a subset of {1, ..., N − 1} with no consecutive elements,
and its energy is the sum of j(N − j) over its entries. The two
recurrences compute the multiplicity of each energy before and after
identifying motifs by independent reflections j ↦ N − j. Reflection
classes are represented by multisets, preserving multiplicity when
both members of a reflected pair occur. Counting the energies with
multiplicity at least two gives the requested counts.
-/

namespace OMA.S_mo_317024

open Finset

def motifs (m : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 m).powerset.filter (fun s => ∀ j ∈ s, j + 1 ∉ s)

def energy (N : ℕ) (s : Finset ℕ) : ℕ := ∑ j ∈ s, j * (N - j)

def signature (N : ℕ) (s : Finset ℕ) : Multiset ℕ :=
  s.val.map (fun j => min j (N - j))

def counts (N : ℕ) : ℕ → ℕ → ℕ
  | 0, e => if e = 0 then 1 else 0
  | 1, e => (if e = 0 then 1 else 0) + (if e = N - 1 then 1 else 0)
  | m + 2, e =>
    counts N (m + 1) e +
      if (m + 2) * (N - (m + 2)) ≤ e then counts N m (e - (m + 2) * (N - (m + 2))) else 0

def classes (N : ℕ) : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, e => if e = 0 then {0} else ∅
  | 1, e => (if e = 0 then {0} else ∅) ∪
      if e = N - 1 then {({min 1 (N - 1)} : Multiset ℕ)} else ∅
  | m + 2, e => classes N (m + 1) e ∪
      if (m + 2) * (N - (m + 2)) ≤ e then
        (classes N m (e - (m + 2) * (N - (m + 2)))).image
          (fun a => min (m + 2) (N - (m + 2)) ::ₘ a)
      else ∅

def collisionCounts (N : ℕ) : ℕ × ℕ :=
  let E := range (N^3 + 1)
  ((E.filter (fun e => 2 ≤ counts N (N - 1) e)).card,
   (E.filter (fun e => 2 ≤ (classes N (N - 1) e).card)).card)

theorem main :
    (∀ N m e : ℕ,
      let fiber := (motifs m).filter (fun s => energy N s = e)
      counts N m e = fiber.card ∧ classes N m e = fiber.image (signature N)) ∧
    (∀ N : ℕ, ∀ s ∈ motifs (N - 1), energy N s ≤ N^3) ∧
    (∀ N : ℕ,
      let M := motifs (N - 1)
      let E := M.image (energy N)
      let F (e : ℕ) := M.filter (fun s => energy N s = e)
      collisionCounts N =
        ((E.filter (fun e => 2 ≤ (F e).card)).card,
         (E.filter (fun e => 2 ≤ ((F e).image (signature N)).card)).card)) ∧
    (∀ (N x y : ℕ), x < N → y < N →
      (min x (N - x) = min y (N - y) ↔ x = y ∨ x = N - y)) := by
  sorry

end OMA.S_mo_317024
