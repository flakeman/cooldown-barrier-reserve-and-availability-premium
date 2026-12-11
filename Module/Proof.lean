import Init

namespace CooldownBarrier

def maxI (a b : Int) : Int :=
  if a ≤ b then b else a

def reserve : Bool → List (Int × Int) → Int
  | _, [] => 0
  | false, (a, _) :: rest => maxI 0 (a + reserve true rest)
  | true, (a, b) :: rest =>
      maxI (maxI 0 (a + reserve true rest)) (b + reserve false rest)

def Safe : Bool → List (Int × Int) → Int → Prop
  | _, [], x => 0 ≤ x
  | false, (a, _) :: rest, x =>
      0 ≤ x ∧ Safe true rest (x - a)
  | true, (a, b) :: rest, x =>
      0 ≤ x ∧ Safe true rest (x - a) ∧ Safe false rest (x - b)

theorem maxI_le_iff (a b c : Int) : maxI a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold maxI
  split <;> omega

theorem le_maxI_left (a b : Int) : a ≤ maxI a b := by
  unfold maxI
  split <;> omega

theorem le_maxI_right (a b : Int) : b ≤ maxI a b := by
  unfold maxI
  split <;> omega

theorem safe_iff_reserve_le (r : Bool) (steps : List (Int × Int)) (x : Int) :
    Safe r steps x ↔ reserve r steps ≤ x := by
  induction steps generalizing r x with
  | nil => cases r <;> simp [Safe, reserve]
  | cons step rest ih =>
      rcases step with ⟨a, b⟩
      cases r <;> simp only [Safe, reserve, maxI_le_iff, ih] <;> omega

theorem reserve_locked_le_ready (steps : List (Int × Int)) :
    reserve false steps ≤ reserve true steps := by
  cases steps with
  | nil => simp [reserve]
  | cons step rest =>
      rcases step with ⟨a, b⟩
      exact le_maxI_left (maxI 0 (a + reserve true rest)) (b + reserve false rest)

theorem availability_premium (a b : Int) (rest : List (Int × Int)) :
    0 ≤ reserve true ((a, b) :: rest) - reserve false ((a, b) :: rest) ∧
      reserve true ((a, b) :: rest) - reserve false ((a, b) :: rest) ≤
        maxI 0 (b - a) := by
  let locked := maxI 0 (a + reserve true rest)
  let burst := b + reserve false rest
  let surcharge := maxI 0 (b - a)
  change 0 ≤ maxI locked burst - locked ∧ maxI locked burst - locked ≤ surcharge
  have hLower := le_maxI_left locked burst
  have hSurchargeZero : 0 ≤ surcharge := le_maxI_left 0 (b - a)
  have hSurchargeDiff : b - a ≤ surcharge := le_maxI_right 0 (b - a)
  have hLocked : a + reserve true rest ≤ locked :=
    le_maxI_right 0 (a + reserve true rest)
  have hFuture := reserve_locked_le_ready rest
  have hBurst : burst ≤ locked + surcharge := by
    dsimp [burst]
    omega
  have hUpper : maxI locked burst ≤ locked + surcharge :=
    (maxI_le_iff locked burst (locked + surcharge)).2 ⟨by omega, hBurst⟩
  omega

end CooldownBarrier
