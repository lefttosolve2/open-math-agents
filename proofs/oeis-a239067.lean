import OMAStatements.S_oeis_a239067
open OMA.S_oeis_a239067
namespace Cert
abbrev T := ℕ × ℕ × ℕ
def triples (s : ℕ) : List T := do
  let a ← List.range (s/2+1)
  guard (0 < a ∧ s ≤ a+16)
  let b ← List.range (s/2+1)
  guard (a ≤ b)
  let c ← List.range (s/2+1)
  guard (b ≤ c)
  return (a,b,c)
def key (s : ℕ) (t : T) :=
  let (a,b,c) := t
  let f := fun k : ℕ => a^k+b^k+c^k+(s-c)^k+(s-b)^k+(s-a)^k
  (f 2, f 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert (s : ℕ) (h : s ≤ 32) : ((triples s).map (key s)).Nodup := by
  interval_cases s <;> decide

def tr (x : Fin 6 → ℕ) : T := (x 0,x 1,x 2)
theorem mem {x : Fin 6 → ℕ} (m : Monotone x) (p : 0 < x 0) (h : x 5 ≤ 16) {s : ℕ}
    (h0 : x 0 + x 5 = s) (h2 : x 2 + x 3 = s) : tr x ∈ triples s := by
  have h01 := m (show (0:Fin 6) ≤ 1 by decide)
  have h12 := m (show (1:Fin 6) ≤ 2 by decide)
  have h23 := m (show (2:Fin 6) ≤ 3 by decide)
  have ha : 0 < x 0 ∧ s ≤ x 0 + 16 := by omega
  simp [triples, tr, List.mem_flatMap, List.mem_range, guard, ha, h01, h12]
  omega

theorem ky {x : Fin 6 → ℕ} {s : ℕ} (h0 : x 0 + x 5 = s) (h1 : x 1 + x 4 = s) (h2 : x 2 + x 3 = s) : key s (tr x) = (psum 2 x, psum 4 x) := by
  simp [key,tr,psum,show s-x 0=x 5 by omega,show s-x 1=x 4 by omega,show s-x 2=x 3 by omega]
end Cert
open Cert
theorem OMA.solution : type_of% @OMA.S_oeis_a239067.main := by
  intro x y hi hs
  rcases hi with ⟨mx,my,px,py,ne,_,e2,_,e4,_⟩
  rcases hs with ⟨a,b,c,d,e⟩
  by_contra! h
  let s := x 0 + x 5
  have h0 : x 0 + x 5 = s := rfl
  have hx := mem mx (px 0) (by omega) h0 (by omega)
  have hy := mem my (py 0) (by omega) (s:=s) (by omega) (by omega)
  have hh := mx (show (0:Fin 6) ≤ 5 by decide)
  have eq := List.inj_on_of_nodup_map (cert s (by omega)) hx hy (by rw [ky h0 (by omega) (by omega),ky (x:=y) (s:=s) (by omega) (by omega) (by omega), e2,e4])
  simp [tr] at eq
  have h3 : x 3 = y 3 := by omega
  have h4 : x 4 = y 4 := by omega
  have h5 : x 5 = y 5 := by omega
  apply ne
  funext i
  fin_cases i <;> first | exact eq.1 | exact eq.2.1 | exact eq.2.2 | exact h3 | exact h4 | exact h5
