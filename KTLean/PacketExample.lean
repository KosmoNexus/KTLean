import KTLean.CayleyDicksonQuaternion
import KTLean.PascalMod3
import KTLean.Fano
import KTLean.Reversibility
import KTLean.AdmissibleProjection

/-!
# A Packet Example with an Address Projection

## Scope

This example chooses packets with three fields: a two-valued block label,
a pair of natural-number address coordinates, and a payload. Its observation
map retains the block and payload. The omitted address is an explicit record.

For pairs of packets, decomposition into observations and addresses and
reconstruction are inverse operations. The chosen transition swaps the two
packets; in the decomposed representation it swaps both pairs of components.
This transition is an involution, so the same map supplies its recovery step.

`controlAt` reads the existing Pascal-modulo-three function at the chosen
address. Later examples may explicitly define an update using this control.
The packet fields, observation map, and swap are definitions of this example.
-/

namespace PacketExample

universe u v

/-- Coordinates at which the Pascal control function is evaluated. -/
structure Address where
  row : Nat
  column : Nat
  deriving DecidableEq, Repr

/-- Read the Pascal-modulo-three control at the supplied coordinates. -/
def controlAt (address : Address) : PascalMod3.Control :=
  PascalMod3.control address.row address.column

/-- The three fields of the chosen packet representation. -/
structure Packet (α : Type u) where
  block : CayleyDicksonQuaternion.Block
  address : Address
  payload : α

/-- Observe the block label and payload of a packet. -/
def observable {α : Type u} (packet : Packet α) :
    CayleyDicksonQuaternion.Block × α :=
  (packet.block, packet.payload)

/-- Exchange the two entries of a pair. -/
def swap {α : Type u} (pair : α × α) : α × α :=
  (pair.2, pair.1)

/-- Apply a function to both entries of a pair. -/
def mapPair {α : Type u} {β : Type v}
    (f : α → β) (pair : α × α) : β × β :=
  (f pair.1, f pair.2)

/-- Applying a function to both entries commutes with swapping them. -/
theorem mapPair_swap {α : Type u} {β : Type v}
    (f : α → β) (pair : α × α) :
    mapPair f (swap pair) = swap (mapPair f pair) := by
  rfl

abbrev PointPacket := Packet Fano.Point
abbrev CompleteState := PointPacket × PointPacket
abbrev VisiblePacket := CayleyDicksonQuaternion.Block × Fano.Point
abbrev VisibleState := VisiblePacket × VisiblePacket
abbrev EscrowRecord := Address × Address
abbrev Token := VisibleState × EscrowRecord

/-- Observe both packets in a complete pair. -/
def observe (complete : CompleteState) : VisibleState :=
  mapPair observable complete

/-- Record the two addresses omitted by the observation map. -/
def escrow (complete : CompleteState) : EscrowRecord :=
  (complete.1.address, complete.2.address)

/-- Separate the observed fields from the address record. -/
def decompose (complete : CompleteState) : Token :=
  (observe complete, escrow complete)

/-- Reassemble a packet from its observed fields and address. -/
def reconstructPacket (visible : VisiblePacket) (address : Address) :
    PointPacket where
  block := visible.1
  address := address
  payload := visible.2

/-- Reassemble both packets from a token. -/
def reconstruct (token : Token) : CompleteState :=
  (reconstructPacket token.1.1 token.2.1,
   reconstructPacket token.1.2 token.2.2)

/-- Separating and reassembling fields returns the original packets. -/
@[simp]
theorem reconstruct_decompose (complete : CompleteState) :
    reconstruct (decompose complete) = complete := by
  rcases complete with ⟨⟨leftBlock, leftAddress, leftPayload⟩,
    ⟨rightBlock, rightAddress, rightPayload⟩⟩
  rfl

/-- Reassembling and separating fields returns the original token. -/
@[simp]
theorem decompose_reconstruct (token : Token) :
    decompose (reconstruct token) = token := by
  rcases token with ⟨⟨⟨leftBlock, leftPayload⟩, ⟨rightBlock, rightPayload⟩⟩,
    ⟨leftAddress, rightAddress⟩⟩
  rfl

/-- Swap the complete packets. -/
def completeStep : CompleteState → CompleteState := swap

/-- Swap the two observed block-and-payload pairs. -/
def visibleStep : VisibleState → VisibleState := swap

/-- Swap the two recorded addresses. -/
def escrowStep : EscrowRecord → EscrowRecord := swap

/-- Swap both pairs of token components. -/
def tokenStep (token : Token) : Token :=
  (visibleStep token.1, escrowStep token.2)

/-- The observation of the packet swap is the swap of the observations. -/
theorem observe_completeStep (complete : CompleteState) :
    observe (completeStep complete) = visibleStep (observe complete) := by
  rfl

/-- Decomposition transports packet swapping to the token step. -/
theorem decompose_completeStep (complete : CompleteState) :
    decompose (completeStep complete) = tokenStep (decompose complete) := by
  rfl

/-- Swapping both component pairs twice returns the original token. -/
theorem tokenStep_involutive : Function.Involutive tokenStep := by
  intro token
  rcases token with ⟨⟨leftVisible, rightVisible⟩, ⟨leftAddress, rightAddress⟩⟩
  rfl

/-- Package the chosen involution with the same map as its inverse. -/
def reversibleToken : ReversibleStep Token :=
  ReversibleStep.ofInvolution tokenStep tokenStep_involutive

/-- The two round trips furnish an exact observation-and-record decomposition. -/
def provenance : KTLean.Provenance CompleteState VisibleState EscrowRecord where
  view := { observe := observe }
  residue := escrow
  rebuild := fun visible addresses => reconstruct (visible, addresses)
  observe_rebuild := by
    intro visible addresses
    exact congrArg Prod.fst (decompose_reconstruct (visible, addresses))
  residue_rebuild := by
    intro visible addresses
    exact congrArg Prod.snd (decompose_reconstruct (visible, addresses))
  rebuild_parts := reconstruct_decompose

/-- The packet observation together with its exact address record. -/
def admissibleProjection :
    KTLean.AdmissibleProjection CompleteState VisibleState EscrowRecord where
  provenance := provenance

end PacketExample
