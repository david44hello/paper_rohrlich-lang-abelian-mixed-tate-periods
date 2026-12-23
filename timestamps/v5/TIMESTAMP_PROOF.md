# Cryptographic Timestamp Proof — paper_rohrlich-lang-abelian-mixed-tate-periods (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rohrlich-lang-abelian-mixed-tate-periods (v5)`
- **Proof Package Generated:** `2026-12-23 02:55:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1b31901c1aeea8a5d7db46bf665221ad866fdf21915cc188242421fa6b73c34f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:55:26 UTC** (signed by DigiCert, serial `0x7AC04108EA0549F3079B99070AB69E6E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf` | 728,887 | `0705b02eba733c5d3ca6c7a223557511f2a5fad29d4bd04b6a2eb1a75dcb469f` |
| `rohrlich_lang_abelian_mixed_tate_periods_v5_source.zip` | 122,599 | `6b1444f260b712cbb3ae44cb8b800a2a0d609cb2c30822d3e3927a7f6661113e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1b31901c1aeea8a5d7db46bf665221ad866fdf21915cc188242421fa6b73c34f`) at **`2026-12-23 02:55:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf.tsr` certifies `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf` (SHA-256 `0705b02eba733c5d3ca6c7a223557511f2a5fad29d4bd04b6a2eb1a75dcb469f`) at **`2026-12-23 02:55:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1b31901c1aeea8a5d7db46bf665221ad866fdf21915cc188242421fa6b73c34f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf.ots` certifies `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf` (SHA-256 `0705b02eba733c5d3ca6c7a223557511f2a5fad29d4bd04b6a2eb1a75dcb469f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549897
- **GitHub:** https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/releases/tag/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549897`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/releases/tag/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf` and `rohrlich_lang_abelian_mixed_tate_periods_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
