import OMAStatements.S_arxiv_1808_02331
import Mathlib

open OMA.S_arxiv_1808_02331

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1808_02331.main) := by
  intro h
  obtain ⟨B, hB⟩ := h Unit 2 (by decide) 1 (by norm_num)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes B
  have hp2 := hp.two_le
  have hh := hB (p*p) (by nlinarith) (by rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hp.ne_zero).length_eq, Nat.primeFactorsList_prime hp]; simp) (by rwa [← pow_two, Nat.Prime.pow_minFac hp (by decide : 2 ≠ 0)])
  have hg (a : Unit → ℕ) : S_arxiv_1808_02331.grade a = a () := by simp [S_arxiv_1808_02331.grade]
  let a : Unit → ℕ := fun _ => p*p
  have ha : S_arxiv_1808_02331.grade a = p*p := hg a
  have hc : IsComposite a := by
    refine ⟨fun _ => p, fun _ => p, ?_, ?_, ?_⟩
    · simpa [hg] using hp2
    · simpa [hg] using hp2
    · intro x
      simp [a]
  letI : Unique {f : Unit → ℕ // S_arxiv_1808_02331.grade f = p*p} := ⟨⟨⟨a, ha⟩⟩, fun f => Subtype.ext (funext fun x => by cases x; exact (hg f.val).symm.trans f.property)⟩
  letI : Unique {f : Unit → ℕ // S_arxiv_1808_02331.grade f = p*p ∧ IsComposite f} := ⟨⟨⟨a, ha, hc⟩⟩, fun f => Subtype.ext (funext fun x => by cases x; exact (hg f.val).symm.trans f.property.1)⟩
  simp [compositeRatio, Nat.card_unique] at hh
