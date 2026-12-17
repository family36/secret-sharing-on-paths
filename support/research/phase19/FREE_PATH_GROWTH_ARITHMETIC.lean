import Std.Tactic

/- Integer edge account only. No physical sharing or observation lemma is axiomatized. -/
namespace FreePathGrowth

private theorem periodic (s L : Nat)
    (h0 : ∀ r : Nat, r < 5 → 2 ^ ((12 * r + s) / 5) ≤ L * 6 ^ r)
    (k : Nat) : 2 ^ ((12 * k + s) / 5) ≤ L * 6 ^ k := by
  let q := k / 5
  let r := k % 5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  have hk : k = r + 5 * q := by
    dsimp [q, r]
    omega
  have he : (12 * k + s) / 5 = (12 * r + s) / 5 + 12 * q := by omega
  have hp : (2 ^ 12 : Nat) ^ q ≤ (6 ^ 5 : Nat) ^ q :=
    Nat.pow_le_pow_left (by decide) _
  calc
    2 ^ ((12 * k + s) / 5) = 2 ^ ((12 * r + s) / 5) * (2 ^ 12) ^ q := by
      rw [he, Nat.pow_add, Nat.pow_mul]
    _ ≤ (L * 6 ^ r) * (6 ^ 5) ^ q := Nat.mul_le_mul (h0 r hr) hp
    _ = L * 6 ^ k := by
      rw [hk, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]

private theorem base0 (r : Nat) (hr : r < 5) :
    2 ^ ((12 * r + 1) / 5) ≤ 1 * 6 ^ r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with h | h | h | h | h <;> subst r <;> decide

private theorem base1 (r : Nat) (hr : r < 5) :
    2 ^ ((12 * r + 5) / 5) ≤ 2 * 6 ^ r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with h | h | h | h | h <;> subst r <;> decide

private theorem base2large (r : Nat) (hr : r < 5) :
    2 ^ ((12 * r + 69) / 5) ≤ (2 * 6 ^ 5) * 6 ^ r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with h | h | h | h | h <;> subst r <;> decide

private theorem pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem residue0 (k b : Nat) (h : 5 * b ≤ 12 * k + 1) :
    2 ^ b ≤ 6 ^ k := by
  have hb : b ≤ (12 * k + 1) / 5 := by omega
  exact Nat.le_trans (pow_mono hb) (by simpa using periodic 1 1 base0 k)

theorem residue1 (k b : Nat) (h : 5 * b ≤ 12 * k + 5) :
    2 ^ b ≤ 2 * 6 ^ k := by
  have hb : b ≤ (12 * k + 5) / 5 := by omega
  exact Nat.le_trans (pow_mono hb) (periodic 5 2 base1 k)

theorem residue2 (k b : Nat) (h : 5 * b ≤ 12 * k + 9)
    (correct5 : k = 1 → b ≤ 3) (correct11 : k = 3 → b ≤ 8) :
    2 ^ b ≤ 2 * 6 ^ k := by
  by_cases hs : k < 5
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with hk | hk | hk | hk | hk
    · subst k
      exact Nat.le_trans (pow_mono (show b ≤ 1 by omega)) (by decide)
    · subst k
      exact Nat.le_trans (pow_mono (correct5 rfl)) (by decide)
    · subst k
      exact Nat.le_trans (pow_mono (show b ≤ 6 by omega)) (by decide)
    · subst k
      exact Nat.le_trans (pow_mono (correct11 rfl)) (by decide)
    · subst k
      exact Nat.le_trans (pow_mono (show b ≤ 11 by omega)) (by decide)
  · let u := k - 5
    have hk : k = 5 + u := by dsimp [u]; omega
    have hb : b ≤ (12 * u + 69) / 5 := by omega
    calc
      2 ^ b ≤ 2 ^ ((12 * u + 69) / 5) := pow_mono hb
      _ ≤ (2 * 6 ^ 5) * 6 ^ u := periodic 69 (2 * 6 ^ 5) base2large u
      _ = 2 * 6 ^ k := by rw [hk, Nat.pow_add, Nat.mul_assoc]

theorem witness_residue0 (r q k b : Nat) (hq : r = q + k)
    (h : 5 * b ≤ 12 * k + 1) : 6 ^ q * 2 ^ b ≤ 6 ^ r := by
  rw [hq, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (residue0 k b h)

theorem witness_residue1 (r q k b : Nat) (hq : r = q + k)
    (h : 5 * b ≤ 12 * k + 5) : 6 ^ q * 2 ^ b ≤ 2 * 6 ^ r := by
  calc
    6 ^ q * 2 ^ b ≤ 6 ^ q * (2 * 6 ^ k) := Nat.mul_le_mul_left _ (residue1 k b h)
    _ = 2 * 6 ^ r := by rw [hq, Nat.pow_add]; ac_rfl

theorem witness_residue2 (r q k b : Nat) (hq : r = q + k)
    (h : 5 * b ≤ 12 * k + 9)
    (correct5 : k = 1 → b ≤ 3) (correct11 : k = 3 → b ≤ 8) :
    6 ^ q * 2 ^ b ≤ 2 * 6 ^ r := by
  calc
    6 ^ q * 2 ^ b ≤ 6 ^ q * (2 * 6 ^ k) := Nat.mul_le_mul_left _ (residue2 k b h correct5 correct11)
    _ = 2 * 6 ^ r := by rw [hq, Nat.pow_add]; ac_rfl

#print axioms witness_residue0
#print axioms witness_residue1
#print axioms witness_residue2
end FreePathGrowth
