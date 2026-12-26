import V6.FanChain

/-! Integer edge charges in hundredths of one unit of deficiency.
The only finite numerical check here concerns the indicated pairs of
degrees from 2 to 35. It is evaluated by Lean's kernel. -/
namespace V6.Graph.FanRates

def rate (d : ℕ) := [0,0,1076,574,383,287,229,191,164,143,127,114,97,82,
  69,59,49,41,34,28,23,18,14,10,7,4,2,1][d]?.getD 0

def extra (d : ℕ) := [0,0,0,165,210,208,189,157,120,82,41][d]?.getD 0

def cost (d : ℕ) := d * rate d + 2 * extra d

private theorem oneCheck : ∀ m : Fin 34,
    let d := m.val + 2
    (d - 1) * rate d ≤ 1149 ∧
    (10 < d → rate d ≤ 114 ∧ extra d = 0) ∧
    (d ≤ 10 → rate d + extra d + (d - 2) * 114 ≤ 1149) ∧
    (31 ≤ d → rate d = 0) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pairCheck : ∀ m n : Fin 34,
    let d := m.val + 2
    let s := n.val + 2
    100 * (35 - d) + (s - 1 - (35 - d)) * rate s ≤ 1149 + cost d := by
  decide +kernel

theorem single {d : ℕ} (lo : 2 ≤ d) (hi : d ≤ 35) :
    (d - 1) * rate d ≤ 1149 ∧
    (10 < d → rate d ≤ 114 ∧ extra d = 0) ∧
    (d ≤ 10 → rate d + extra d + (d - 2) * 114 ≤ 1149) ∧
    (31 ≤ d → rate d = 0) := by
  have h := oneCheck ⟨d-2,by omega⟩
  dsimp only at h
  rwa [Nat.sub_add_cancel lo] at h

theorem pair {d s q : ℕ} (dl : 2 ≤ d) (dh : d ≤ 35) (sl : 2 ≤ s) (sh : s ≤ 35)
    (h : q ≤ 35-d) (sq : q + 2 ≤ s) :
    100 * q + (s - 1 - q) * rate s ≤ 1149 + cost d := by
  have b := pairCheck ⟨d-2,by omega⟩ ⟨s-2,by omega⟩
  dsimp only at b
  rw [Nat.sub_add_cancel dl, Nat.sub_add_cancel sl] at b
  by_cases u : rate s ≤ 100
  · have z : s - 1 - q ≤ (s - 1 - (35-d)) + (35-d-q) := by omega
    have a := Nat.mul_le_mul_right (rate s) z
    rw [Nat.add_mul] at a
    have v := Nat.mul_le_mul_left (35-d-q) u
    omega
  · have a := Nat.mul_le_mul_left q (le_of_not_ge u)
    have v := (single sl sh).1
    rw [show s - 1 = s - 1 - q + q by omega, Nat.add_mul] at v
    omega

end V6.Graph.FanRates
