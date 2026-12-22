# Cryptographic Timestamp Proof — paper_rohrlich-lang-abelian-mixed-tate-periods (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rohrlich-lang-abelian-mixed-tate-periods (v4)`
- **Proof Package Generated:** `2026-12-22 22:46:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9723fb3a6bdf8a3c38ee0e1cfb4bedc845dfa498b22c6f24cf29e504fc653582`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 22:46:10 UTC** (signed by DigiCert, serial `0x7ACBDC38DD723856F1A0C380FFF1AEDF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 22:46 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf` | 727,665 | `835337ae76e37eeac7ff5bcc0c35155046163ad8a6540d692dd7fd622555c180` |
| `rohrlich_lang_abelian_mixed_tate_periods_v4_source.zip` | 122,166 | `365cabe4ae6d2f86301e3f24d60a8887e7495247bc05f2a8a349aeae1da81ada` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9723fb3a6bdf8a3c38ee0e1cfb4bedc845dfa498b22c6f24cf29e504fc653582`) at **`2026-12-22 22:46:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf.tsr` certifies `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf` (SHA-256 `835337ae76e37eeac7ff5bcc0c35155046163ad8a6540d692dd7fd622555c180`) at **`2026-12-22 22:46:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9723fb3a6bdf8a3c38ee0e1cfb4bedc845dfa498b22c6f24cf29e504fc653582`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:46 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf.ots` certifies `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf` (SHA-256 `835337ae76e37eeac7ff5bcc0c35155046163ad8a6540d692dd7fd622555c180`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:46 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25546061
- **GitHub:** https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25546061`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_rohrlich-lang-abelian-mixed-tate-periods (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf` and `rohrlich_lang_abelian_mixed_tate_periods_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
