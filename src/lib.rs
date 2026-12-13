// Copyright (C) 2019-2026 Daniel Mueller <deso@posteo.net>
// SPDX-License-Identifier: GPL-3.0-or-later

//! A crate containing a number type suitable for use in financial
//! contexts.

#[cfg(all(feature = "num-v02", feature = "num-v04"))]
compile_error!("Only one of the features 'num-v02' and 'num-v04' can be enabled");

#[cfg(feature = "num-v02")]
pub use num_bigint_v02 as num_bigint;
#[cfg(feature = "num-v04")]
pub use num_bigint_v04 as num_bigint;
#[cfg(feature = "num-v02")]
pub use num_rational_v02 as num_rational;
#[cfg(feature = "num-v04")]
pub use num_rational_v04 as num_rational;

mod num;
#[cfg(feature = "serde")]
mod ser;

pub use crate::num::CustomDisplay;
pub use crate::num::Num;
pub use crate::num::Num32;
pub use crate::num::Num64;
pub use crate::num::ParseNumError;
