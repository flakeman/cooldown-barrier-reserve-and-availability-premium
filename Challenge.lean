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

-- Prove these two targets with the definitions above.
def ExactReserveTarget : Prop :=
  ∀ (r : Bool) (steps : List (Int × Int)) (x : Int),
    Safe r steps x ↔ reserve r steps ≤ x

def AvailabilityPremiumTarget : Prop :=
  ∀ (a b : Int) (rest : List (Int × Int)),
    0 ≤ reserve true ((a, b) :: rest) - reserve false ((a, b) :: rest) ∧
      reserve true ((a, b) :: rest) - reserve false ((a, b) :: rest) ≤
        maxI 0 (b - a)

end CooldownBarrier
