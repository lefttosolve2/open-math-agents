import A24Lucas

/-! Check each intermediate modular square against an explicit residue. -/
namespace Erdos1052.Fifth73.Cert

def powerTraceOK (a p : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], e, r => e == 0 && r == 1 % p
  | x::xs, e, r =>
      e != 0 && r == (if e%2=0 then x*x%p else x*x%p*a%p) &&
        powerTraceOK a p xs (e/2) x

theorem powerTrace_sound {a p : ℕ} (xs : List ℕ) (e r : ℕ)
    (h : powerTraceOK a p xs e r=true) : modPower a e p=r := by
  induction xs generalizing e r with
  | nil =>
    simp only [powerTraceOK,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,modPower]; simpa using h.2.symm
  | cons x xs ih =>
    simp only [powerTraceOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    rw [modPower,dif_neg h.1.1,ih (e/2) x h.2]
    exact h.1.2.symm

def factorTracesOK (p a : ℕ) : List ℕ → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | q::qs, (r,xs)::rest =>
      r%p != 1 && powerTraceOK a p xs ((p-1)/q) r && factorTracesOK p a qs rest
  | _, _ => false

theorem factorTraces_sound {p a : ℕ} (qs : List ℕ) (ts : List (ℕ × List ℕ))
    (h : factorTracesOK p a qs ts=true) : ∀ q ∈ qs, modPower a ((p-1)/q) p % p ≠ 1 := by
  induction qs generalizing ts with
  | nil => simp
  | cons q qs ih =>
    cases ts with
    | nil => simp [factorTracesOK] at h
    | cons t ts =>
      obtain ⟨r,xs⟩ := t
      simp only [factorTracesOK,Bool.and_eq_true,bne_iff_ne] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · rw [powerTrace_sound _ _ _ h.1.2]; exact h.1.1
      · exact ih ts h.2 _ mem

def traceLucasOK (p a : ℕ) (fs top : List ℕ) (ts : List (ℕ × List ℕ)) : Bool :=
  decide (1<p) && fs.prod == p-1 && powerTraceOK a p top (p-1) 1 &&
    factorTracesOK p a fs.eraseDups ts

theorem lucas_by_trace {p a : ℕ} {fs top : List ℕ} {ts : List (ℕ × List ℕ)}
    (pr : ∀ q ∈ fs, q.Prime) (h : traceLucasOK p a fs top ts=true) : p.Prime := by
  simp only [traceLucasOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,fac⟩,pow⟩,rest⟩ := h
  apply lucas_of_certificate (a:=a) pr
  simp only [lucasOK,certPower_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,bne_iff_ne]
  exact ⟨⟨⟨hp,fac⟩,powerTrace_sound _ _ _ pow⟩,fun q mem =>
    factorTraces_sound _ _ rest q (List.mem_eraseDups.mpr mem)⟩
end Erdos1052.Fifth73.Cert
